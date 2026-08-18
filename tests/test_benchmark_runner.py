from pathlib import Path

import run_benchmarks


def test_configure_output_dir_resolves_relative_to_project_root(monkeypatch, tmp_path):
    monkeypatch.setattr(run_benchmarks, "BASE_DIR", tmp_path)
    monkeypatch.setattr(run_benchmarks, "OUTPUT_DIR", tmp_path / "original")

    output_dir = run_benchmarks.configure_output_dir("results/baseline")

    assert output_dir == tmp_path / "results" / "baseline"
    assert run_benchmarks.get_output_file(
        "benchmarks/Consensus/Consensus"
    ) == output_dir / "benchmarks" / "Consensus.out"


def test_configure_output_dir_preserves_absolute_path(monkeypatch, tmp_path):
    monkeypatch.setattr(run_benchmarks, "OUTPUT_DIR", Path("unused"))
    output_dir = run_benchmarks.configure_output_dir(tmp_path / "ablation")

    assert output_dir == tmp_path / "ablation"


def test_resolve_output_dir_uses_project_root(monkeypatch, tmp_path):
    monkeypatch.setattr(run_benchmarks, "BASE_DIR", tmp_path)

    assert run_benchmarks.resolve_output_dir("outputs/reproduced") == (
        tmp_path / "outputs" / "reproduced"
    )
