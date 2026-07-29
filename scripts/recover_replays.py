#!/usr/bin/env python3
"""Recover replay JSONL files from the saved benchmark syntax traces."""

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from run_benchmarks import BENCHMARKS


OUTPUT_DIR = ROOT / "outputs" / "benchmarks"
REPLAY_DIR = ROOT / "replays"
MODEL = "anthropic/claude-opus-4.6"
MONGO = "MongoLoglessDynamicRaft"


def strip_clause_antecedent(clause: str) -> str | None:
    clause = clause.strip()
    if not clause.startswith(r"\A "):
        return None

    depth = 0
    colon = -1
    for index, char in enumerate(clause):
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth -= 1
        elif char == ":" and depth == 0:
            colon = index
            break
    if colon < 0:
        return None

    prefix = clause[: colon + 1]
    body = clause[colon + 1 :].lstrip()
    depth = 0
    for index in range(len(body) - 1):
        char = body[index]
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth -= 1
        elif body[index : index + 2] == "=>" and depth == 0:
            consequent = body[index + 2 :].strip()
            if consequent and consequent != "TRUE":
                return f"{prefix} {consequent}"
            return None
    return None


def recover_seed(text: str, source_sha256: str) -> tuple[int, str]:
    match = re.search(r"Namespace\(.*?\bseed=(\d+)", text)
    if not match:
        match = re.search(r"Reproduce with:.*?--seed (\d+)", text)
    if match:
        return int(match.group(1)), "recorded"
    seed = int(source_sha256[:12], 16) % 999999 + 1
    return seed, "derived-from-source-hash-original-seed-redacted"


def recover_rounds(text: str, spec_name: str) -> list[list[str]]:
    lines = text.splitlines()
    starts = [
        index
        for index, line in enumerate(lines)
        if re.fullmatch(r"LLM generated \d+ complete invariant clauses", line)
    ]
    rounds = []
    for round_index, start in enumerate(starts):
        end = starts[round_index + 1] if round_index + 1 < len(starts) else len(lines)
        block = lines[start:end]
        count_line = next(
            (
                line
                for line in block
                if re.fullmatch(
                    r"Generated \d+ candidate invariant clauses from LLM", line
                )
            ),
            None,
        )
        if count_line is None:
            raise ValueError(f"{spec_name} round {round_index + 1} has no candidate count")
        candidate_count = int(count_line.split()[1])

        clauses = []
        for line in block:
            match = re.match(r"  \[SyntaxCheck\] (?:PASS|FAIL): (.*)$", line)
            if match:
                clause = match.group(1).replace("\\\\", "\\")
                if clause not in clauses:
                    clauses.append(clause)

        stripped_targets = {
            stripped
            for clause in clauses
            if (stripped := strip_clause_antecedent(clause)) in clauses
        }
        originals = [clause for clause in clauses if clause not in stripped_targets]
        if len(originals) != candidate_count:
            raise ValueError(
                f"{spec_name} round {round_index + 1}: recovered "
                f"{len(originals)} clauses, expected {candidate_count}"
            )
        rounds.append(originals)
    return rounds


def write_replay(spec_name: str) -> None:
    source = OUTPUT_DIR / f"{spec_name}.out"
    source_bytes = source.read_bytes()
    source_sha256 = hashlib.sha256(source_bytes).hexdigest()
    text = source_bytes.decode()
    seed, seed_provenance = recover_seed(text, source_sha256)
    rounds = recover_rounds(text, spec_name)
    checker = (
        "tlc"
        if any("all_tlc=True" in line for line in text.splitlines()[:5])
        else "apalache"
    )

    entries = [
        {
            "type": "metadata",
            "format": "i3dp-llm-execution-log",
            "version": 1,
            "spec_name": spec_name,
            "seed": seed,
            "seed_provenance": seed_provenance,
            "checker": checker,
            "reconstruction": "syntax-closure-inversion",
            "source": f"outputs/benchmarks/{spec_name}.out",
            "source_sha256": source_sha256,
            "completion_count": len(rounds),
        }
    ]
    for sequence, clauses in enumerate(rounds):
        prompt = f"Recovered {spec_name} prompt for LLM round {sequence + 1}"
        response = json.dumps(
            [
                {
                    "clause_name": (
                        f"recovered_round_{sequence + 1}_clause_{index + 1}"
                    ),
                    "clause": clause,
                }
                for index, clause in enumerate(clauses)
            ],
            ensure_ascii=False,
        )
        entries.append(
            {
                "type": "completion",
                "sequence": sequence,
                "model": MODEL,
                "prompt_sha256": hashlib.sha256(prompt.encode()).hexdigest(),
                "prompt": prompt,
                "response": response,
            }
        )

    target = REPLAY_DIR / f"{spec_name}.recovered.jsonl"
    target.write_text(
        "".join(json.dumps(entry, ensure_ascii=False) + "\n" for entry in entries)
    )
    print(
        f"{spec_name}: {len(rounds)} completion(s), seed={seed} "
        f"({seed_provenance}), checker={checker}"
    )


def main() -> None:
    REPLAY_DIR.mkdir(exist_ok=True)
    for benchmark in BENCHMARKS:
        spec_name = Path(benchmark).name
        if spec_name == MONGO:
            continue
        write_replay(spec_name)


if __name__ == "__main__":
    main()
