"""Regression tests for frame-independent CTI coverage checks."""

from unittest.mock import patch

import pytest

from i3dp.core import InductiveInvGen
from i3dp.llm_interface import LLMExecutionLogError, LLMReplayExhaustedError
from i3dp.tla_gen import generate_invs_with_llm
from i3dp.utils import CTI


def _make_invgen() -> InductiveInvGen:
    return InductiveInvGen(
        specname="test",
        specdir="/tmp",
        llm_model_name="test-model",
    )


def _make_cti(x: int) -> CTI:
    return CTI(pre={"x": x}, post={"x": x + 1})


def _make_obligations(invgen: InductiveInvGen, count: int):
    return [invgen._make_obligation(1, _make_cti(x)) for x in range(count)]


def test_prompt_cti_selection_preserves_small_pool_order() -> None:
    invgen = _make_invgen()
    obligations = _make_obligations(invgen, 5)

    selected = invgen._select_prompt_obligations(obligations)

    assert selected == obligations


def test_prompt_cti_selection_prioritizes_new_and_least_shown() -> None:
    invgen = _make_invgen()
    obligations = _make_obligations(invgen, 7)

    assert invgen._select_prompt_obligations(obligations[:5]) == obligations[:5]
    assert invgen._select_prompt_obligations(obligations[:6]) == [
        obligations[index] for index in (0, 5, 1, 2, 3)
    ]
    assert invgen._select_prompt_obligations(obligations) == [
        obligations[index] for index in (0, 6, 4, 5, 1)
    ]


def test_prompt_cti_selection_eventually_shows_fixed_pool() -> None:
    invgen = _make_invgen()
    obligations = _make_obligations(invgen, 10)

    selected = set()
    for _ in range(3):
        selected.update(invgen._select_prompt_obligations(obligations))

    assert selected == set(obligations)


def test_prompt_cti_selection_immediately_shows_growing_pool_tail() -> None:
    invgen = _make_invgen()
    obligations = _make_obligations(invgen, 20)

    for size in range(5, len(obligations) + 1):
        selected = invgen._select_prompt_obligations(obligations[:size])
        assert obligations[size - 1] in selected


def test_prompt_selection_does_not_limit_full_pool_coverage() -> None:
    invgen = _make_invgen()
    obligations = _make_obligations(invgen, 7)
    all_cti_ids = {
        str(hash(invgen._obligation_to_cti(obligation))) for obligation in obligations
    }

    with patch.object(
        invgen,
        "_gen_and_check",
        return_value=(["candidate"], ["candidate"]),
    ) as generate, patch.object(
        invgen,
        "_compute_clause_coverage_map",
        return_value={"candidate": all_cti_ids},
    ) as coverage:
        scores, _, _, _ = invgen._score_obligation_pool(obligations)

    assert len(generate.call_args.args[0]) == 5
    assert len(coverage.call_args.args[1]) == 7
    assert scores[0].covered_cti_ids == frozenset(all_cti_ids)


def test_tla_generation_renders_all_preselected_ctis(tmp_path) -> None:
    (tmp_path / "test.tla").write_text("---- MODULE test ----\n====\n")
    selected_ctis = [f"state-{index}" for index in range(6)]

    with patch(
        "i3dp.tla_gen.generate_separator_with_llm",
        return_value=[],
    ) as generate:
        generate_invs_with_llm(
            spec_name="test",
            spec_dir=str(tmp_path),
            model_name="test-model",
            ctis=selected_ctis,
        )

    assert (
        generate.call_args.kwargs["bad_state_print"].split("\n---\n") == selected_ctis
    )


def test_indquickcheck_does_not_filter_ctis_through_f1() -> None:
    invgen = _make_invgen()
    invgen.strengthening_conjuncts = [("Strengthening0", "x > 0")]

    spec = invgen.make_indquickcheck_tla_spec(
        "Test_IndQuickCheck",
        ["y > 0"],
        [_make_cti(1)],
    )

    assert "Strengthening0" not in spec
    assert "CTICheckInit ==\n    /\\ kCTIs\n    /\\ InvVals\n" in spec


def test_cti_elim_map_rejects_missing_requested_states(caplog) -> None:
    invgen = _make_invgen()
    cti = _make_cti(1)

    with patch.object(
        invgen,
        "_cti_elim_map_run_chunk",
        return_value=(b"", b""),
    ), patch.object(
        invgen,
        "_load_chunk_json",
        return_value=({"states": []}, False),
    ):
        result, incomplete = invgen._cti_elim_map(
            ["candidate"],
            ["candidate"],
            [[cti]],
            {str(hash(cti))},
        )

    assert result == {"candidate": set()}
    assert incomplete is True
    assert "omitted 1 of 1 requested state(s)" in caplog.text


def test_optional_push_repair_skips_replay_exhaustion() -> None:
    invgen = _make_invgen()
    obligation = invgen._make_obligation(
        1,
        _make_cti(5),
        origin="push_failure",
    )

    with patch.object(
        invgen,
        "_score_clause_pool_for_obligations",
        return_value=([], {}, []),
    ), patch.object(
        invgen,
        "_score_obligation_pool",
        side_effect=LLMReplayExhaustedError("replay exhausted"),
    ), patch.object(invgen, "_score_retained_clause_pool") as retained_mock:
        clause, covered_ids = invgen._learn_clause_for_push_failure(obligation)

    assert clause is None
    assert covered_ids == set()
    retained_mock.assert_not_called()


def test_optional_push_repair_propagates_other_replay_errors() -> None:
    invgen = _make_invgen()
    obligation = invgen._make_obligation(
        1,
        _make_cti(5),
        origin="push_failure",
    )

    with patch.object(
        invgen,
        "_score_clause_pool_for_obligations",
        return_value=([], {}, []),
    ), patch.object(
        invgen,
        "_score_obligation_pool",
        side_effect=LLMExecutionLogError("invalid replay log"),
    ):
        with pytest.raises(LLMExecutionLogError, match="invalid replay log"):
            invgen._learn_clause_for_push_failure(obligation)
