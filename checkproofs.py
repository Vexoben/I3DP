#!/usr/bin/env python3
"""
TLAPS proof-checking report generator for I3DP.

Traverses all *_IndProofs.tla files under benchmarks/, runs TLAPS on each,
and prints a summary report.
"""

import subprocess
import sys
from pathlib import Path
from typing import List, Tuple

BASE_DIR = Path(__file__).resolve().parent
BENCHMARKS_DIR = BASE_DIR / "benchmarks"


def find_proof_files() -> List[Path]:
    """Return sorted list of all *_IndProofs.tla files under benchmarks/.
    MongoLoglessDynamicRaft is placed last since its proof is the largest.
    """
    files = sorted(BENCHMARKS_DIR.glob("*/*_IndProofs.tla"))
    mldr = [f for f in files if "MongoLoglessDynamicRaft" in str(f)]
    others = [f for f in files if "MongoLoglessDynamicRaft" not in str(f)]
    return others + mldr


def run_tlapm(proof_file: Path) -> Tuple[bool, str]:
    """Run tlapm on a proof file.  Returns (success, output)."""
    cmd = ["tlapm", str(proof_file)]
    try:
        result = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=600,
            cwd=BASE_DIR,
        )
        output = result.stdout + result.stderr
        success = (
            result.returncode == 0
            and "obligations proved" in output.lower()
            and "obligations failed" not in output.lower()
        )
        return success, output
    except subprocess.TimeoutExpired:
        return False, "TIMEOUT after 600s"
    except FileNotFoundError:
        return False, "ERROR: tlapm not found on PATH"


def extract_theorem_status(output: str) -> str:
    """Extract the result status line from tlapm output."""
    for line in output.splitlines():
        if "obligations proved" in line.lower() or "obligations failed" in line.lower():
            return line.strip()
    return ""


def main() -> int:
    if len(sys.argv) > 1:
        name = sys.argv[1]
        proof_file = BENCHMARKS_DIR / name / f"{name}_IndProofs.tla"
        if not proof_file.exists():
            print(f"No proof file found: {proof_file}")
            return 1
        proof_files = [proof_file]
    else:
        proof_files = find_proof_files()

    if not proof_files:
        print("No *_IndProofs.tla files found under benchmarks/.")
        return 1

    passed = 0
    failed = 0
    errors: List[Tuple[str, str]] = []

    print("=" * 60)
    print("TLAPS PROOF-CHECKING REPORT")
    print("=" * 60)
    print(f"Found {len(proof_files)} proof file(s)\n")

    for proof_file in proof_files:
        benchmark = proof_file.parent.name
        print(f"[{benchmark}] {proof_file.name} ... ", end="", flush=True)
        success, output = run_tlapm(proof_file)
        status = extract_theorem_status(output)

        if success:
            print("PASS")
            passed += 1
        else:
            print("FAIL")
            failed += 1
            errors.append((benchmark, status or output[:120]))

    print("\n" + "=" * 60)
    print(f"Passed:  {passed}")
    print(f"Failed:  {failed}")
    print(f"Total:   {len(proof_files)}")
    print("=" * 60)

    if errors:
        print("\nFailures:")
        for benchmark, detail in errors:
            print(f"  - {benchmark}: {detail}")

    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
