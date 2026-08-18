from unittest.mock import patch

import pytest

from i3dp.tlc_wrapper import (
    TLCError,
    _validate_tlc_exit,
    classify_tlc_outcome,
    runtlc_check_violated_invariants,
)


@pytest.mark.parametrize(
    ("exit_code", "lines"),
    [
        (0, ["Starting...", "Finished in 00s"]),
        (12, ["Error: Invariant Inv0 is violated.", "Finished in 00s"]),
        (12, ["Error: Invariant Inv0 is violated by the initial state:"]),
        (151, ["Error: The invariant of Inv0 is equal to FALSE"]),
    ],
)
def test_invariant_check_accepts_expected_tlc_outcomes(exit_code, lines) -> None:
    assert classify_tlc_outcome(exit_code, lines, mode="invariant_check").accepted


@pytest.mark.parametrize(
    ("exit_code", "lines", "reason"),
    [
        (13, ["Error: Temporal properties were violated."], "exit code 13"),
        (75, ["Error: The model checking worker's queue is full."], "exit code 75"),
    ],
)
def test_invariant_check_rejects_unexpected_tlc_outcomes(
    exit_code, lines, reason
) -> None:
    outcome = classify_tlc_outcome(exit_code, lines, mode="invariant_check")

    assert outcome.accepted is False
    assert reason in (outcome.reason or "").lower()


def test_equal_false_is_reported_as_a_violated_invariant() -> None:
    with patch(
        "i3dp.tlc_wrapper.runtlc",
        return_value=[
            "Error: The invariant of Inv0 is equal to FALSE",
            "Finished in 00s",
        ],
    ):
        assert runtlc_check_violated_invariants("Spec") == {"Inv0"}


def test_cti_generation_accepts_violation_with_parsed_trace() -> None:
    outcome = classify_tlc_outcome(
        255,
        ["Error: Invariant InvStrengthened is violated."],
        mode="cti_generation",
        parsed_cti_count=3,
    )

    assert outcome.accepted


@pytest.mark.parametrize(
    ("exit_code", "lines", "parsed_ctis", "reason"),
    [
        (
            255,
            ["Error: Invariant InvStrengthened is violated."],
            0,
            "without parsed CTIs",
        ),
        (11, ["Error: Deadlock reached."], 1, "deadlock"),
        (
            10,
            ["Error: Assumption line 1, col 1 to line 1, col 5 of module M is false."],
            1,
            "assumption",
        ),
        (12, ["Finished in 00s"], 2, "without invariant-violation evidence"),
    ],
)
def test_cti_generation_rejects_ambiguous_or_invalid_outcomes(
    exit_code, lines, parsed_ctis, reason
) -> None:
    outcome = classify_tlc_outcome(
        exit_code,
        lines,
        mode="cti_generation",
        parsed_cti_count=parsed_ctis,
    )

    assert outcome.accepted is False
    assert reason.lower() in (outcome.reason or "").lower()


def test_tlc_outcome_rejects_fatal_stderr() -> None:
    outcome = classify_tlc_outcome(
        0,
        ["Finished in 00s"],
        ["java.lang.OutOfMemoryError: Java heap space"],
        mode="invariant_check",
    )

    assert outcome.accepted is False
    assert "fatal error" in (outcome.reason or "").lower()


def test_validate_tlc_exit_raises_for_unparsed_violation() -> None:
    with pytest.raises(TLCError, match="without parsed CTIs"):
        _validate_tlc_exit(
            255,
            b"",
            ["Error: Invariant Inv0 is violated."],
            mode="cti_generation",
            parsed_cti_count=0,
        )
