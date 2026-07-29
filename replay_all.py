#!/usr/bin/env python3
"""Replay the complete benchmark suite without LLM API calls."""

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

from run_benchmarks import BENCHMARKS, resolve_benchmark_name


ROOT = Path(__file__).resolve().parent
REPLAY_DIR = ROOT / "replays"
OUTPUT_DIR = ROOT / "outputs" / "replays"


def load_replay_metadata(path: Path) -> dict:
    with path.open(encoding="utf-8") as handle:
        return json.loads(handle.readline())


def replay_benchmark(benchmark: str) -> bool:
    spec_name = Path(benchmark).name
    replay_path = REPLAY_DIR / f"{spec_name}.recovered.jsonl"
    metadata = load_replay_metadata(replay_path)
    command = [
        sys.executable,
        "-m",
        "i3dp.cli",
        "--spec",
        benchmark,
        "--llm-replay",
        str(replay_path),
        "--status-ui",
        "off",
    ]
    if metadata["checker"] == "tlc":
        command.append("--all_tlc")

    output_path = OUTPUT_DIR / f"{spec_name}.out"
    print(f"\n{'=' * 72}")
    print(f"Replaying {spec_name}")
    print(f"Log: {output_path}")
    print(f"{'=' * 72}")

    environment = dict(os.environ)
    environment.pop("OPENROUTER_API_KEY", None)
    with output_path.open("w", encoding="utf-8", buffering=1) as output:
        process = subprocess.Popen(
            command,
            cwd=ROOT,
            env=environment,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            bufsize=1,
        )
        assert process.stdout is not None
        for line in process.stdout:
            print(line, end="")
            output.write(line)
        return_code = process.wait()

    text = output_path.read_text()
    success = (
        return_code == 0
        and "Inductive invariant found!" in text
        and "LLM replay consumed all" in text
    )
    print(f"[{'PASS' if success else 'FAIL'}] {spec_name}")
    return success


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Replay I3DP benchmarks without LLM API calls."
    )
    parser.add_argument(
        "benchmark",
        nargs="?",
        help="Specific benchmark to replay (default: complete benchmark suite).",
    )
    args = parser.parse_args(argv)

    benchmarks = BENCHMARKS
    if args.benchmark:
        benchmark = resolve_benchmark_name(args.benchmark)
        if benchmark not in BENCHMARKS:
            parser.error(f"unknown replay benchmark: {args.benchmark}")
        benchmarks = [benchmark]

    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    results = []
    for benchmark in benchmarks:
        results.append((Path(benchmark).name, replay_benchmark(benchmark)))

    passed = sum(success for _, success in results)
    failed = [name for name, success in results if not success]
    print(f"\nReplay summary: {passed}/{len(results)} passed")
    if failed:
        print(f"Failed: {', '.join(failed)}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
