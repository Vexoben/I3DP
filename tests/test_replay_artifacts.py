import hashlib
import json
from pathlib import Path

import evaluate_replays
import replay_all
from i3dp.core import InductiveInvGen
from i3dp.llm_interface import parse_invariants_from_llm
from run_benchmarks import BENCHMARKS
from scripts.recover_replays import recover_rounds


ROOT = Path(__file__).resolve().parents[1]
REPLAY_DIR = ROOT / "replays"


def test_replay_artifacts_cover_complete_benchmark_suite():
    expected = {Path(benchmark).name for benchmark in BENCHMARKS}
    actual = {path.name.removesuffix(".recovered.jsonl") for path in REPLAY_DIR.glob("*.recovered.jsonl")}

    assert actual == expected


def test_replay_artifacts_match_saved_syntax_traces():
    completion_count = 0
    for benchmark in BENCHMARKS:
        spec_name = Path(benchmark).name
        replay_path = REPLAY_DIR / f"{spec_name}.recovered.jsonl"
        entries = [json.loads(line) for line in replay_path.read_text().splitlines()]
        metadata = entries[0]
        completions = entries[1:]

        assert metadata["format"] == "i3dp-llm-execution-log"
        assert metadata["version"] == 1
        assert metadata["spec_name"] == spec_name
        assert metadata["checker"] in {"apalache", "tlc"}
        assert metadata["completion_count"] == len(completions)

        source = ROOT / metadata["source"]
        assert hashlib.sha256(source.read_bytes()).hexdigest() == metadata["source_sha256"]

        if spec_name != "MongoLoglessDynamicRaft":
            recovered_rounds = recover_rounds(source.read_text(), spec_name)
            replay_rounds = []
            for sequence, entry in enumerate(completions):
                assert entry["sequence"] == sequence
                clauses = [
                    item["clause"]
                    for item in parse_invariants_from_llm(entry["response"])
                ]
                replay_rounds.append(clauses)
            assert replay_rounds == recovered_rounds
        completion_count += len(completions)

    assert completion_count == 79


def test_replay_runner_selects_single_benchmark(monkeypatch, tmp_path):
    replayed = []
    monkeypatch.setattr(replay_all, "OUTPUT_DIR", tmp_path)
    monkeypatch.setattr(
        replay_all,
        "replay_benchmark",
        lambda benchmark: replayed.append(benchmark) or True,
    )

    assert replay_all.main(["MongoLoglessDynamicRaft"]) == 0
    assert replayed == [
        "benchmarks/MongoLoglessDynamicRaft/MongoLoglessDynamicRaft"
    ]


def test_final_clause_minimization_skips_only_mongo():
    for spec_name, expected_calls in (
        ("MongoLoglessDynamicRaft", []),
        ("Simple", [2]),
    ):
        invgen = object.__new__(InductiveInvGen)
        invgen.tlc_pool = None
        invgen.specname = spec_name
        calls = []
        invgen._greedy_minimize_final_frame_clauses = calls.append
        invgen._set_output_frame = lambda level: None
        invgen._update_status_box = lambda **kwargs: None
        invgen._write_ind_inv = lambda: None
        invgen._frame_clauses = lambda level: ("Safety", "ClauseA")
        invgen._conjunction_expr = lambda clauses, include_typeok: "Inv"
        invgen._holds_on_initial_states = lambda expr: True
        invgen._find_final_inductive_counterexample = lambda base, target: None

        assert invgen._finalize_ic3_success(2)
        assert calls == expected_calls


def test_replay_evaluation_requires_all_completions(
    monkeypatch, tmp_path, capsys
):
    output_path = tmp_path / "Simple.out"
    output_path.write_text(
        "Total time: 12.5s\n"
        "Inductive invariant found!\n"
    )
    assert not evaluate_replays.parse_replay_output(output_path).success

    output_path.write_text(
        "LLM replay consumed all 2 recorded completions\n"
        "Total time: 12.5s\n"
        "Inductive invariant found!\n"
    )
    monkeypatch.setattr(evaluate_replays, "OUTPUT_DIR", tmp_path)

    assert evaluate_replays.main() == 0
    output = capsys.readouterr().out
    assert "Found 1 replay output files" in output
    assert "Overall passed: 1 / 29" in output
