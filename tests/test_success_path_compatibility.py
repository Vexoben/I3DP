import argparse
from types import SimpleNamespace
from unittest.mock import patch

import pytest

from i3dp import cli
from i3dp.core import CandidateScore, InductiveInvGen
from i3dp.tlc_wrapper import classify_tlc_outcome
from i3dp.utils import CTI


def test_historical_apalache_command_line_is_accepted() -> None:
    args = cli.parse_args(
        [
            "--spec",
            "benchmarks/MongoLoglessDynamicRaft/MongoLoglessDynamicRaft",
            "--use_apalache",
            "--status-ui",
            "off",
            "--seed",
            "509814",
            "--apalache-heap-gb",
            "12",
            "--debug",
            "--trace-tlc",
            "--no-cleanup",
        ]
    )

    settings = cli.RunSettings.from_args(args)

    assert args.use_apalache is True
    assert settings.use_apalache is True
    assert settings.force_tlc is False
    assert settings.seed == 509814
    assert settings.apalache_heap_gb == 12


def test_apalache_compatibility_flag_conflicts_with_tlc() -> None:
    with pytest.raises(SystemExit):
        cli.parse_args(
            [
                "--spec",
                "benchmarks/Simple/Simple",
                "--use_apalache",
                "--tlc",
            ]
        )


def test_create_invgen_accepts_historical_config_keys(monkeypatch) -> None:
    captured = {}

    def fake_invgen(**kwargs):
        captured.update(kwargs)
        return SimpleNamespace()

    monkeypatch.setattr(cli, "InductiveInvGen", fake_invgen)
    spec_inputs = cli.SpecInputs(
        spec_path=cli.Path("Spec"),
        specname="Spec",
        specdir=".",
        spec_config={
            "safety": "SafeSpec",
            "constants": "CONSTANT N",
            "state_constraint": "CONSTRAINT StateConstraint",
        },
    )
    settings = cli.RunSettings(
        seed=1,
        requested_seed=1,
        tlc_workers=1,
        llm_model_name=None,
        status_ui="off",
        use_apalache=True,
        force_tlc=False,
        requested_apalache_heap_gb=12,
        apalache_heap_gb=12,
        apalache_heap_source="cli",
        detected_total_ram_gb=None,
    )

    cli._create_invgen(spec_inputs, settings, SimpleNamespace(java_exe="java"))

    assert captured["safety"] == "SafeSpec"
    assert captured["state_constraint"] == "CONSTRAINT StateConstraint"


def test_finalize_success_runs_exact_inductive_check() -> None:
    invgen = InductiveInvGen(
        specdir=".",
        specname="MongoLoglessDynamicRaft",
        safety="Safety",
        use_apalache=True,
    )
    invgen._replace_frame(1, ["ClauseA"])

    with (
        patch.object(invgen, "_holds_on_initial_states", return_value=True) as init_check,
        patch.object(
            invgen,
            "_find_final_inductive_counterexample",
            return_value=None,
        ) as exact_check,
        patch.object(invgen, "_set_output_frame"),
        patch.object(invgen, "_write_ind_inv"),
    ):
        assert invgen._finalize_ic3_success(1) is True

    init_check.assert_called_once()
    exact_check.assert_called_once()
    assert invgen.is_inductive is True


def test_finalize_success_rejects_exact_counterexample() -> None:
    invgen = InductiveInvGen(
        specdir=".",
        specname="MongoLoglessDynamicRaft",
        safety="Safety",
        use_apalache=True,
    )
    invgen._replace_frame(1, ["ClauseA"])
    counterexample = CTI(pre={"x": "0"}, post={"x": "1"})

    with (
        patch.object(invgen, "_holds_on_initial_states", return_value=True),
        patch.object(
            invgen,
            "_find_final_inductive_counterexample",
            return_value=counterexample,
        ),
        patch.object(
            invgen,
            "_counterexample_starts_from_initial_state",
            return_value=False,
        ),
        patch.object(invgen, "_write_ind_inv") as write_inv,
    ):
        assert invgen._finalize_ic3_success(1) is False

    write_inv.assert_not_called()
    assert invgen.is_inductive is False


def test_tlc_does_not_accept_unparsed_violation_trace() -> None:
    outcome = classify_tlc_outcome(
        0,
        ["Error: Invariant TargetInv is violated."],
        mode="cti_generation",
        parsed_cti_count=0,
    )

    assert outcome.accepted is False
    assert "without parsed CTIs" in outcome.reason


def test_frontier_query_uses_apalache() -> None:
    invgen = InductiveInvGen(specdir=".", specname="Test", use_apalache=True)
    counterexample = CTI(pre={"x": "1"}, post={"x": "2"})

    with (
        patch.object(
            invgen,
            "_run_apalache_query_ctis",
            return_value={counterexample},
        ) as apalache_query,
        patch.object(
            invgen,
            "_filter_frame_excluded_ctis",
            return_value=[counterexample],
        ),
        patch.object(invgen, "_run_ic3_query") as tlc_query,
    ):
        assert invgen.query_frontier_bad_successor(2) == counterexample

    apalache_query.assert_called_once()
    tlc_query.assert_not_called()


def test_clause_push_query_uses_apalache() -> None:
    invgen = InductiveInvGen(specdir=".", specname="Test", use_apalache=True)
    counterexample = CTI(pre={"x": "1"}, post={"x": "2"})

    with (
        patch.object(invgen, "_frame_base_expr", return_value="/\\ x = 1"),
        patch.object(
            invgen,
            "_run_apalache_query_ctis",
            return_value={counterexample},
        ) as apalache_query,
        patch.object(
            invgen,
            "_filter_frame_excluded_ctis",
            return_value=[counterexample],
        ),
        patch.object(invgen, "_run_ic3_query") as tlc_query,
    ):
        assert invgen.query_clause_counterexample(1, "x > 0") == counterexample

    apalache_query.assert_called_once_with(
        "ClauseL1Apalache",
        base_pred="/\\ x = 1",
        bad_pred="~(x > 0)",
        require_one_step_transition=True,
    )
    tlc_query.assert_not_called()


def test_final_exact_check_uses_apalache() -> None:
    invgen = InductiveInvGen(specdir=".", specname="Test", use_apalache=True)
    counterexample = CTI(pre={"x": "1"}, post={"x": "2"})

    with (
        patch.object(
            invgen,
            "_run_apalache_query_ctis",
            return_value={counterexample},
        ) as apalache_query,
        patch.object(invgen, "_run_ic3_query") as tlc_query,
    ):
        result = invgen._find_final_inductive_counterexample("/\\ x = 1", "x > 0")

    assert result == counterexample
    apalache_query.assert_called_once()
    tlc_query.assert_not_called()


def test_existing_clause_pool_is_checked_before_llm() -> None:
    invgen = InductiveInvGen(specdir=".", specname="Test")
    obligation = invgen._make_obligation(
        2,
        CTI(pre={"x": "1"}, post={"x": "2"}),
    )
    obligation_id = str(hash(invgen._obligation_to_cti(obligation)))
    score = CandidateScore(
        clause="cached_clause",
        covered_cti_ids=frozenset({obligation_id}),
        source="existing",
    )

    with (
        patch.object(
            invgen,
            "_score_clause_pool_for_obligations",
            return_value=([score], {}, []),
        ),
        patch.object(
            invgen,
            "_is_clause_admissible_to_frame",
            return_value=True,
        ),
        patch.object(invgen, "_score_obligation_pool") as llm_round,
    ):
        clause, covered = invgen._learn_clause_for_obligations([obligation])

    assert clause == "cached_clause"
    assert covered == {obligation_id}
    llm_round.assert_not_called()


def test_push_restarts_after_source_frame_growth() -> None:
    invgen = InductiveInvGen(specdir=".", specname="Test")
    invgen._init_frames()
    invgen._append_empty_frame()
    invgen._append_empty_frame()
    invgen._replace_frame(1, ["x > 0"])
    counterexample = CTI(pre={"x": "5"}, post={"x": "6"})
    queries = {"x > 0": 0, "x # 5": 0}

    def query(_level, clause, **_kwargs):
        queries[clause] += 1
        if clause == "x > 0" and queries[clause] == 1:
            return counterexample
        return None

    def block(_level, _counterexample):
        invgen._replace_frame(1, ["x > 0", "x # 5"])
        return True

    with (
        patch.object(
            invgen,
            "_cached_clause_counterexample",
            side_effect=query,
        ) as clause_query,
        patch.object(
            invgen,
            "_block_push_failure_witness",
            side_effect=block,
        ) as blocker,
    ):
        assert invgen._push_clauses_forward() == 1

    assert [call.args[:2] for call in clause_query.call_args_list] == [
        (1, "x > 0"),
        (1, "x > 0"),
        (1, "x # 5"),
    ]
    blocker.assert_called_once_with(1, counterexample)
    assert set(invgen._visible_frame_clauses(2)) == {"x > 0", "x # 5"}
