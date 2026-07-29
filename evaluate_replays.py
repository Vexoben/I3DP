#!/usr/bin/env python3
"""Evaluate saved offline replay outputs."""

from pathlib import Path

from evaluate_benchmarks import (
    add_missing_benchmark_results,
    collect_output_files,
    generate_paper_table,
    generate_summary,
    parse_output_file,
)


ROOT = Path(__file__).resolve().parent
OUTPUT_DIR = ROOT / "outputs" / "replays"


def parse_replay_output(filepath: Path):
    result = parse_output_file(filepath)
    content = filepath.read_text()
    result.success = result.success and "LLM replay consumed all" in content
    return result


def main() -> int:
    if not OUTPUT_DIR.exists():
        print(f"Replay output directory does not exist: {OUTPUT_DIR}")
        return 1

    output_files = collect_output_files(OUTPUT_DIR)
    if not output_files:
        print(f"No replay output files found in: {OUTPUT_DIR}")
        return 1

    results = [
        parse_replay_output(output_file) for output_file in output_files
    ]
    results = add_missing_benchmark_results(results)

    print(f"Found {len(output_files)} replay output files")
    print(generate_paper_table(results, primary_label="Replay"))
    print()
    print(generate_summary(results, primary_label="Replay"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
