#!/usr/bin/env python3
"""Reconstruct the historical MongoLoglessDynamicRaft round-24 prompt.

The successful March 18 run predates prompt recording.  This script replays the
finite-reachable clause memory from the archived stdout and TLC transcript.  It
then rebuilds the prompt with the historical prompt builder, dedicated LLM spec,
and the exact 14-state obligation bucket.
"""

from __future__ import annotations

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor, as_completed
import difflib
import hashlib
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Sequence


PROJECT_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT_ROOT / "src"))

from i3dp.llm_interface import (  # noqa: E402
    build_prompt_from_trace,
    build_quantifier_templates,
    parse_invariants_from_llm,
)


SOURCE_REF = "mldr-development"
ARCHIVE_ROOT = "historical_runs/mldr-20260318-success/artifacts"
STDOUT_PATH = f"{ARCHIVE_ROOT}/MongoLoglessDynamicRaft.success.out"
TLC_PATH = (
    f"{ARCHIVE_ROOT}/"
    "MongoLoglessDynamicRaft.tlc.20260318_131111_059215.log"
)
SPEC_PATH = "benchmarks/MongoLoglessDynamicRaft/MongoLoglessDynamicRaft.llm.tla"
TARGET_ROUND = 24
MODEL = "anthropic/claude-opus-4.6"
TARGET_OUTER_PREFIXES = (
    "\\A s, t \\in Server :",
    "\\A s,t \\in Server :",
)
TARGET_QUORUM_BODY = (
    "\\A Q \\in QuorumsAt(s) : \\E n \\in Q : "
    "currentTerm[n] >= currentTerm[t] \\/ IsNewerConfig(n, s)"
)
PROMPT_SECTION_HEADINGS = (
    "## Specification",
    "## Counterexample States (generalize, don't negate literally)",
    "## Quantifier Templates",
    "## Existing Clauses (do not repeat)",
    "## Known True on Finite Reachable States (newest reachable-check results first)",
    "## Known False on Finite Reachable States (newest reachable-check results first)",
)


@dataclass(frozen=True)
class RoundResult:
    candidates: tuple[str, ...]
    true_clauses: tuple[str, ...]
    false_clauses: tuple[str, ...]
    witness_blocks: tuple[str, ...]


def git_show(path: str, ref: str = SOURCE_REF) -> str:
    return subprocess.check_output(
        ["git", "show", f"{ref}:{path}"],
        cwd=PROJECT_ROOT,
        text=True,
    )


def clause_order(clauses: Iterable[str]) -> tuple[str, ...]:
    return tuple(
        sorted({clause for clause in clauses if clause}, key=lambda c: (len(c), c))
    )


def parse_stdout_rounds(stdout: str) -> list[dict[str, object]]:
    rounds: list[dict[str, object]] = []
    current: dict[str, object] | None = None
    for line in stdout.splitlines():
        generated = re.search(r"LLM generated (\d+) complete invariant clauses", line)
        if generated:
            current = {
                "llm_count": int(generated.group(1)),
                "syntax_passes": [],
            }
            rounds.append(current)
            continue
        if current is None:
            continue
        syntax_pass = re.match(r"  \[SyntaxCheck\] PASS: (.*)", line)
        if syntax_pass:
            displayed_clause = syntax_pass.group(1)
            cast_passes = current["syntax_passes"]
            assert isinstance(cast_passes, list)
            cast_passes.append(displayed_clause.replace("\\\\", "\\"))
            continue
        checked = re.search(r"Checking (\d+) candidate invariants", line)
        if checked:
            current["checked_count"] = int(checked.group(1))
            continue
        found = re.search(r"Found (\d+) / (\d+) candidate invariants", line)
        if found:
            current["true_count"] = int(found.group(1))
            current["checked_denominator"] = int(found.group(2))

    if len(rounds) != 38:
        raise ValueError(f"Expected 38 LLM rounds, found {len(rounds)}")
    for index, round_data in enumerate(rounds, 1):
        passes = round_data["syntax_passes"]
        assert isinstance(passes, list)
        unique_count = len(set(passes))
        expected = round_data.get("checked_count")
        denominator = round_data.get("checked_denominator")
        if unique_count != expected or unique_count != denominator:
            raise ValueError(
                f"Round {index}: {unique_count} unique syntax passes, "
                f"checked={expected}, denominator={denominator}"
            )
    return rounds


def command_blocks(transcript: str) -> list[str]:
    return re.split(r"(?=^=== TLC command \[runtlc\])", transcript, flags=re.M)


def relevant_command_blocks(transcript: str) -> list[tuple[str, str]]:
    relevant: list[tuple[str, str]] = []
    for block in command_blocks(transcript):
        if "MongoLoglessDynamicRaft_InvCheck_509814" in block:
            relevant.append(("check", block))
        elif "MongoLoglessDynamicRaft_InvWitness_509814_" in block:
            relevant.append(("witness", block))
    return relevant


def violated_indices(block: str) -> set[int]:
    violated = {
        int(index)
        for index in re.findall(r"Invariant Inv(\d+) is violated", block)
    }
    violated.update(
        int(index)
        for index in re.findall(
            r"The invariant of Inv(\d+) is equal to FALSE", block
        )
    )
    return violated


def replay_round_results(
    stdout_rounds: Sequence[dict[str, object]], transcript: str
) -> list[RoundResult]:
    relevant = relevant_command_blocks(transcript)
    results: list[RoundResult] = []
    round_index = 0

    for position, (kind, check_block) in enumerate(relevant):
        if kind != "check":
            continue
        round_data = stdout_rounds[round_index]
        passes = round_data["syntax_passes"]
        assert isinstance(passes, list)
        candidates = tuple(sorted(set(passes)))
        violated = violated_indices(check_block)
        if violated and max(violated) >= len(candidates):
            raise ValueError(
                f"Round {round_index + 1}: violated index outside candidate list"
            )
        true_clauses = tuple(
            clause for index, clause in enumerate(candidates) if index not in violated
        )
        false_clauses = tuple(
            clause for index, clause in enumerate(candidates) if index in violated
        )
        expected_true = round_data.get("true_count")
        if len(true_clauses) != expected_true:
            raise ValueError(
                f"Round {round_index + 1}: reconstructed {len(true_clauses)} true "
                f"clauses, expected {expected_true}"
            )

        witness_blocks: list[str] = []
        next_position = position + 1
        while (
            next_position < len(relevant)
            and relevant[next_position][0] == "witness"
        ):
            witness_blocks.append(relevant[next_position][1])
            next_position += 1

        results.append(
            RoundResult(
                candidates=candidates,
                true_clauses=true_clauses,
                false_clauses=false_clauses,
                witness_blocks=tuple(witness_blocks),
            )
        )
        round_index += 1

    if round_index != len(stdout_rounds):
        raise ValueError(
            f"Matched {round_index} TLC check batches to {len(stdout_rounds)} rounds"
        )
    return results


def normalize_tlc_line(line: str) -> str:
    match = re.match(r"\[(?:stdout|stderr)\]\[[^\]]+\]\s?(.*)$", line)
    return match.group(1) if match else line


def collect_state(lines: Sequence[str], start: int) -> tuple[str, int]:
    state_lines: list[str] = []
    index = start
    while index < len(lines):
        line = normalize_tlc_line(lines[index])
        if not line:
            break
        if line.startswith("/\\ "):
            state_lines.append(line)
        index += 1
    return " ".join(state_lines).strip(), index


def parse_witness_counterexample(block: str) -> str | None:
    lines = block.splitlines()
    for index, raw_line in enumerate(lines):
        line = normalize_tlc_line(raw_line)
        if re.search(r"Invariant Inv0 is violated by the initial state:", line):
            state, _ = collect_state(lines, index + 1)
            return state or None

    states: list[str] = []
    behavior_seen = False
    index = 0
    while index < len(lines):
        line = normalize_tlc_line(lines[index])
        if "Error: The behavior up to this point is:" in line:
            behavior_seen = True
        elif behavior_seen and re.match(r"State \d+:", line):
            state, index = collect_state(lines, index + 1)
            if state:
                states.append(state)
        index += 1
    if len(states) >= 2:
        return f"POST: {states[-1]}\nPRE: {states[-2]}"
    if states:
        return states[-1]
    return None


def replay_memory(
    results: Sequence[RoundResult], stop_after_round: int
) -> dict[str, object]:
    true_memory: set[str] = set()
    false_memory: set[str] = set()
    counterexamples: dict[str, str] = {}
    retained: set[str] = set()
    recent_true: tuple[str, ...] = ()
    recent_false: tuple[str, ...] = ()
    witness_calls = 0

    for round_number, result in enumerate(results[:stop_after_round], 1):
        normalized_true = clause_order(result.true_clauses)
        normalized_false = clause_order(result.false_clauses)
        new_false = tuple(
            clause
            for clause in normalized_false
            if clause not in false_memory or clause not in counterexamples
        )
        if len(new_false) != len(result.witness_blocks):
            raise ValueError(
                f"Round {round_number}: replay expects {len(new_false)} witness "
                f"calls, transcript contains {len(result.witness_blocks)}"
            )
        for clause, witness_block in zip(new_false, result.witness_blocks):
            counterexample = parse_witness_counterexample(witness_block)
            if counterexample:
                counterexamples[clause] = counterexample
        witness_calls += len(result.witness_blocks)

        recent_true = normalized_true
        recent_false = normalized_false
        true_memory.update(
            clause for clause in normalized_true if clause not in false_memory
        )
        true_memory.difference_update(normalized_false)
        false_memory.update(normalized_false)
        retained.update(result.true_clauses)

    existing = clause_order(retained)
    known_false = prioritize_recent(recent_false, false_memory)
    known_true = prioritize_recent(
        recent_true,
        true_memory,
        excluded=set(existing) | set(known_false),
    )
    return {
        "existing": existing,
        "known_true": known_true,
        "known_false": known_false,
        "recent_true": recent_true,
        "recent_false": recent_false,
        "counterexamples": counterexamples,
        "true_memory": true_memory,
        "false_memory": false_memory,
        "witness_calls": witness_calls,
    }


def prioritize_recent(
    recent: Iterable[str],
    all_clauses: Iterable[str],
    excluded: Iterable[str] = (),
) -> tuple[str, ...]:
    excluded_set = set(excluded)
    ordered_recent = tuple(
        clause for clause in clause_order(recent) if clause not in excluded_set
    )
    recent_set = set(ordered_recent)
    ordered_older = tuple(
        clause
        for clause in clause_order(all_clauses)
        if clause not in excluded_set and clause not in recent_set
    )
    return ordered_recent + ordered_older


def extract_h24_states(stdout: str) -> list[str]:
    matching_lines = [
        line
        for line in stdout.splitlines()
        if "Solving obligation frame=1 bucket_size=14" in line
        and "pre_states=" in line
    ]
    if len(matching_lines) != 1:
        raise ValueError(
            f"Expected one 14-state H24 obligation line, found {len(matching_lines)}"
        )
    literal = matching_lines[0].split("pre_states=", 1)[1]
    states = ast.literal_eval(literal)
    if not isinstance(states, list) or len(states) != 14:
        raise ValueError("H24 pre_states did not decode to a 14-element list")
    if not all(isinstance(state, str) for state in states):
        raise ValueError("H24 pre_states contains a non-string entry")
    return states


def write_artifacts(output_dir: Path) -> dict[str, object]:
    stdout = git_show(STDOUT_PATH)
    transcript = git_show(TLC_PATH)
    spec_content = git_show(SPEC_PATH)
    stdout_rounds = parse_stdout_rounds(stdout)
    results = replay_round_results(stdout_rounds, transcript)
    memory = replay_memory(results, stop_after_round=TARGET_ROUND - 1)
    states = extract_h24_states(stdout)

    existing = memory["existing"]
    known_true = memory["known_true"]
    known_false = memory["known_false"]
    counterexamples = memory["counterexamples"]
    recent_false = memory["recent_false"]
    assert isinstance(existing, tuple)
    assert isinstance(known_true, tuple)
    assert isinstance(known_false, tuple)
    assert isinstance(counterexamples, dict)
    assert isinstance(recent_false, tuple)

    prompt = build_prompt_from_trace(
        bad_state_print="\n---\n".join(states),
        spec_content=spec_content,
        quantifier_templates=build_quantifier_templates(spec_content),
        existing_clauses=list(existing),
        known_true_clauses=list(known_true),
        known_false_clauses=list(known_false),
        known_false_counterexamples=counterexamples,
    )
    prompt_sha256 = hashlib.sha256(prompt.encode("utf-8")).hexdigest()
    known_false_empty_prompt = build_prompt_from_trace(
        bad_state_print="\n---\n".join(states),
        spec_content=spec_content,
        quantifier_templates=build_quantifier_templates(spec_content),
        existing_clauses=list(existing),
        known_true_clauses=list(known_true),
        known_false_clauses=[],
        known_false_counterexamples={},
    )

    output_dir.mkdir(parents=True, exist_ok=True)
    prompt_path = output_dir / "h24.prompt.txt"
    known_false_empty_path = output_dir / "h24.known-false-empty.prompt.txt"
    summary_path = output_dir / "h24.replay-summary.json"
    sections_path = output_dir / "h24.memory-sections.md"
    prompt_path.write_text(prompt + "\n", encoding="utf-8")
    known_false_empty_path.write_text(
        known_false_empty_prompt + "\n", encoding="utf-8"
    )

    shown_existing = list(existing[:20])
    shown_known_false = list(known_false[:20])
    summary: dict[str, object] = {
        "source_ref": SOURCE_REF,
        "target_round": TARGET_ROUND,
        "validated_llm_rounds": len(results),
        "replayed_prior_rounds": TARGET_ROUND - 1,
        "replayed_witness_calls": memory["witness_calls"],
        "h24_witness_state_count": len(states),
        "existing_clause_count": len(existing),
        "known_true_clause_count": len(known_true),
        "known_false_clause_count": len(known_false),
        "recent_false_clause_count": len(recent_false),
        "false_counterexample_count": len(counterexamples),
        "prompt_character_count": len(prompt),
        "prompt_sha256": prompt_sha256,
        "known_false_empty_prompt_character_count": len(known_false_empty_prompt),
        "known_false_empty_prompt_sha256": hashlib.sha256(
            known_false_empty_prompt.encode("utf-8")
        ).hexdigest(),
        "shown_existing_clauses": shown_existing,
        "shown_known_false_clauses": shown_known_false,
        "shown_known_false_counterexample_count": sum(
            clause in counterexamples for clause in shown_known_false
        ),
    }
    summary_path.write_text(
        json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    section_lines = [
        "# Reconstructed MLDR H24 memory sections",
        "",
        f"- Existing clauses in memory: {len(existing)} (prompt shows 20)",
        f"- Known true clauses: {len(known_true)}",
        f"- Known false clauses: {len(known_false)} (prompt shows 20)",
        f"- Recent known false clauses: {len(recent_false)}",
        f"- Stored false counterexamples: {len(counterexamples)}",
        "",
        "## Existing Clauses (shown in prompt)",
        "",
    ]
    section_lines.extend(
        f"{index}. `{clause}`"
        for index, clause in enumerate(shown_existing, 1)
    )
    section_lines.extend(["", "## Known True (shown in prompt)", "", "_Empty._", ""])
    section_lines.extend(["## Known False (shown in prompt)", ""])
    for index, clause in enumerate(shown_known_false, 1):
        recency = "recent" if clause in set(recent_false) else "older"
        section_lines.append(f"{index}. ({recency}) `{clause}`")
        counterexample = counterexamples.get(clause)
        if counterexample:
            normalized_counterexample = re.sub(r"\s+", " ", counterexample).strip()
            section_lines.append(
                f"   - Counterexample: `{normalized_counterexample}`"
            )
    sections_path.write_text("\n".join(section_lines) + "\n", encoding="utf-8")
    return summary


def sample_once(
    prompt: str,
    sample_index: int,
    max_tokens: int | None = None,
) -> dict[str, object]:
    try:
        from openai import OpenAI
    except ImportError as error:
        raise RuntimeError(
            "The openai package is required for live sampling"
        ) from error

    api_key = os.getenv("OPENROUTER_API_KEY")
    if not api_key:
        raise RuntimeError("OPENROUTER_API_KEY is not set")
    client = OpenAI(api_key=api_key, base_url="https://openrouter.ai/api/v1")
    request: dict[str, object] = {
        "model": MODEL,
        "messages": [{"role": "user", "content": prompt}],
        "timeout": 120.0,
    }
    if max_tokens is not None:
        request["max_tokens"] = max_tokens
    response = client.chat.completions.create(
        **request,
    )
    content = response.choices[0].message.content or ""
    parsed = parse_invariants_from_llm(content)
    clauses = [item["clause"] for item in parsed]
    hits = [
        clause
        for clause in clauses
        if clause.startswith(TARGET_OUTER_PREFIXES) and TARGET_QUORUM_BODY in clause
    ]
    usage = response.usage.model_dump() if response.usage is not None else None
    return {
        "sample": sample_index,
        "request": {
            "model": MODEL,
            "fields": list(request),
            "timeout": 120.0,
            **({"max_tokens": max_tokens} if max_tokens is not None else {}),
        },
        "response_id": response.id,
        "response_model": response.model,
        "finish_reason": response.choices[0].finish_reason,
        "usage": usage,
        "parsed_clause_count": len(clauses),
        "target_path_hit": bool(hits),
        "target_path_clauses": hits,
        "parsed_clauses": clauses,
        "response": content,
    }


def sample_prompt(
    output_dir: Path,
    count: int,
    *,
    prompt_filename: str,
    output_filename: str,
    condition: str,
    max_tokens: int | None = None,
) -> dict[str, object]:
    prompt_path = output_dir / prompt_filename
    prompt = prompt_path.read_text(encoding="utf-8").rstrip("\n")
    prompt_sha256 = hashlib.sha256(prompt.encode("utf-8")).hexdigest()
    samples: list[dict[str, object]] = []
    errors: list[dict[str, object]] = []
    with ThreadPoolExecutor(max_workers=min(count, 5)) as executor:
        futures = {
            executor.submit(
                sample_once, prompt, sample_index, max_tokens
            ): sample_index
            for sample_index in range(1, count + 1)
        }
        for future in as_completed(futures):
            sample_index = futures[future]
            try:
                samples.append(future.result())
            except Exception as error:
                errors.append(
                    {
                        "type": "error",
                        "sample": sample_index,
                        "error_type": type(error).__name__,
                        "status_code": getattr(error, "status_code", None),
                    }
                )
    samples.sort(key=lambda item: int(item["sample"]))
    errors.sort(key=lambda item: int(item["sample"]))

    output_path = output_dir / output_filename
    with output_path.open("w", encoding="utf-8") as handle:
        metadata = {
            "type": "metadata",
            "model": MODEL,
            "sample_count": count,
            "successful_sample_count": len(samples),
            "error_count": len(errors),
            "prompt_sha256": prompt_sha256,
            "request_fields": [
                "model",
                "messages",
                "timeout",
                *(("max_tokens",) if max_tokens is not None else ()),
            ],
            **({"max_tokens": max_tokens} if max_tokens is not None else {}),
            "condition": condition,
            "target_used_only_for_post_hoc_scoring": True,
        }
        handle.write(json.dumps(metadata, ensure_ascii=False) + "\n")
        for sample in samples:
            handle.write(json.dumps(sample, ensure_ascii=False) + "\n")
        for error in errors:
            handle.write(json.dumps(error, ensure_ascii=False) + "\n")
    return {
        "sample_count": count,
        "successful_sample_count": len(samples),
        "error_count": len(errors),
        "target_path_hits": sum(bool(item["target_path_hit"]) for item in samples),
        "finish_reasons": [item["finish_reason"] for item in samples],
        "parsed_clause_counts": [item["parsed_clause_count"] for item in samples],
        "output": str(output_path),
    }


def split_prompt_sections(prompt: str) -> dict[str, str]:
    sections: dict[str, str] = {}
    for index, heading in enumerate(PROMPT_SECTION_HEADINGS):
        start = prompt.index(heading) + len(heading)
        end = (
            prompt.index(PROMPT_SECTION_HEADINGS[index + 1])
            if index + 1 < len(PROMPT_SECTION_HEADINGS)
            else len(prompt)
        )
        sections[heading] = prompt[start:end].strip()
    return sections


def extract_runtime_prompt(log_path: Path, round_number: int) -> str:
    marker = "\n=== New LLM Prompt or Response ===\n"
    entries = log_path.read_text(encoding="utf-8").split(marker)[1:]
    prompt_index = (round_number - 1) * 2
    if prompt_index >= len(entries):
        raise ValueError(
            f"Runtime prompt log has {len(entries)} entries; "
            f"round {round_number} requires entry {prompt_index + 1}"
        )
    prompt = entries[prompt_index].strip()
    if not prompt.startswith("Generate TLA+ inductive invariant clauses"):
        raise ValueError(
            f"Entry {prompt_index + 1} is not an invariant-generation prompt"
        )
    return prompt


def compare_runtime_prompt(
    output_dir: Path, log_path: Path, round_number: int = TARGET_ROUND
) -> dict[str, object]:
    runtime_prompt = extract_runtime_prompt(log_path, round_number)
    reconstructed_path = output_dir / "h24.prompt.txt"
    reconstructed_prompt = reconstructed_path.read_text(encoding="utf-8").strip()
    runtime_path = output_dir / "h24.runtime-replay.prompt.txt"
    diff_path = output_dir / "h24.runtime-vs-reconstruction.diff"
    summary_path = output_dir / "h24.runtime-diff-summary.json"

    runtime_path.write_text(runtime_prompt + "\n", encoding="utf-8")
    diff = difflib.unified_diff(
        reconstructed_prompt.splitlines(keepends=True),
        runtime_prompt.splitlines(keepends=True),
        fromfile="h24.prompt.txt",
        tofile="h24.runtime-replay.prompt.txt",
    )
    diff_path.write_text("".join(diff), encoding="utf-8")

    runtime_sections = split_prompt_sections(runtime_prompt)
    reconstructed_sections = split_prompt_sections(reconstructed_prompt)
    state_heading = PROMPT_SECTION_HEADINGS[1]
    false_heading = PROMPT_SECTION_HEADINGS[-1]
    runtime_false_lines = runtime_sections[false_heading].splitlines()
    reconstructed_false_lines = reconstructed_sections[false_heading].splitlines()
    runtime_false_clauses = [
        line
        for line in runtime_false_lines
        if line.startswith("- ") and not line.startswith("- ...")
    ]
    reconstructed_false_clauses = [
        line
        for line in reconstructed_false_lines
        if line.startswith("- ") and not line.startswith("- ...")
    ]
    differing_false_counterexample_lines = sum(
        runtime_line != reconstructed_line
        for runtime_line, reconstructed_line in zip(
            runtime_false_lines, reconstructed_false_lines
        )
        if runtime_line.startswith("  Counterexample:")
        and reconstructed_line.startswith("  Counterexample:")
    )
    section_equality = {
        heading: runtime_sections[heading] == reconstructed_sections[heading]
        for heading in PROMPT_SECTION_HEADINGS
    }
    summary: dict[str, object] = {
        "runtime_log": str(log_path),
        "round": round_number,
        "runtime_prompt_character_count": len(runtime_prompt),
        "runtime_prompt_sha256": hashlib.sha256(
            runtime_prompt.encode("utf-8")
        ).hexdigest(),
        "reconstructed_prompt_character_count": len(reconstructed_prompt),
        "reconstructed_prompt_sha256": hashlib.sha256(
            reconstructed_prompt.encode("utf-8")
        ).hexdigest(),
        "section_equality": section_equality,
        "runtime_counterexample_state_count": (
            runtime_sections[state_heading].count("\n---\n") + 1
        ),
        "reconstructed_counterexample_state_count": (
            reconstructed_sections[state_heading].count("\n---\n") + 1
        ),
        "known_false_clause_lists_equal": (
            runtime_false_clauses == reconstructed_false_clauses
        ),
        "shown_known_false_clause_count": len(runtime_false_clauses),
        "differing_known_false_counterexample_lines": (
            differing_false_counterexample_lines
        ),
    }
    summary_path.write_text(
        json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    return summary


def summarize_existing_samples(output_dir: Path) -> dict[str, object]:
    conditions = {
        "full": sorted(output_dir.glob("h24.default-samples*.jsonl")),
        "runtime_replay": sorted(
            output_dir.glob("h24.runtime-replay.default-samples*.jsonl")
        ),
        "known_false_empty": sorted(
            output_dir.glob("h24.known-false-empty.default-samples*.jsonl")
        ),
    }
    summary: dict[str, object] = {}
    for condition, paths in conditions.items():
        rows: list[dict[str, object]] = []
        for path in paths:
            lines = path.read_text(encoding="utf-8").splitlines()
            rows.extend(
                row
                for line in lines[1:]
                if "parsed_clauses" in (row := json.loads(line))
            )
        if not rows:
            continue

        counts = {
            "samples": 0,
            "clauses": 0,
            "outer_quorum": 0,
            "term_t_skeleton": 0,
            "newer_ns": 0,
            "both_branches": 0,
            "target": 0,
        }
        cost = 0.0
        for row in rows:
            clauses = row["parsed_clauses"]
            assert isinstance(clauses, list)
            counts["samples"] += 1
            counts["clauses"] += len(clauses)
            usage = row.get("usage") or {}
            assert isinstance(usage, dict)
            cost += float(usage.get("cost") or 0.0)
            flags = {
                "outer_quorum": False,
                "term_t_skeleton": False,
                "newer_ns": False,
                "both_branches": False,
            }
            for clause in clauses:
                assert isinstance(clause, str)
                outer = clause.startswith(TARGET_OUTER_PREFIXES)
                quorum = (
                    "\\A Q \\in QuorumsAt(s) : \\E n \\in Q :" in clause
                )
                term_t = "currentTerm[n] >= currentTerm[t]" in clause
                newer_ns = (
                    "IsNewerConfig(n, s)" in clause
                    or "NewerConfig(CV(n), CV(s))" in clause
                )
                flags["outer_quorum"] |= outer and quorum
                flags["term_t_skeleton"] |= outer and quorum and term_t
                flags["newer_ns"] |= outer and quorum and newer_ns
                flags["both_branches"] |= (
                    outer and quorum and term_t and newer_ns
                )
            for key, present in flags.items():
                counts[key] += int(present)
            counts["target"] += int(bool(row["target_path_hit"]))
        summary[condition] = {
            **counts,
            "cost_usd": round(cost, 6),
            "files": [path.name for path in paths],
        }

    if summary:
        summary_path = output_dir / "h24.experiment-summary.json"
        summary_path.write_text(
            json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=PROJECT_ROOT / "analysis" / "mldr-h24-replay",
    )
    parser.add_argument(
        "--sample-count",
        type=int,
        default=0,
        help=(
            "Run this many independent default OpenRouter samples after "
            "reconstruction."
        ),
    )
    parser.add_argument(
        "--sample-known-false-empty",
        type=int,
        default=0,
        help="Sample a matched prompt with only the Known False section emptied.",
    )
    parser.add_argument(
        "--runtime-log",
        type=Path,
        help="Extract round 24 from an I3DP llm_prompts.log and compare it.",
    )
    parser.add_argument(
        "--sample-runtime",
        type=int,
        default=0,
        help="Sample the runtime-captured round-24 prompt.",
    )
    parser.add_argument(
        "--runtime-max-tokens",
        type=int,
        help="Optional output cap for runtime-prompt sampling.",
    )
    args = parser.parse_args()
    summary = write_artifacts(args.output_dir)
    result: dict[str, object] = {"reconstruction": summary}
    if args.runtime_log:
        result["runtime_comparison"] = compare_runtime_prompt(
            args.output_dir, args.runtime_log
        )
    if args.sample_count:
        if args.sample_count < 1:
            parser.error("--sample-count must be positive")
        result["sampling"] = sample_prompt(
            args.output_dir,
            args.sample_count,
            prompt_filename="h24.prompt.txt",
            output_filename="h24.default-samples.jsonl",
            condition="reconstructed_h24",
        )
    if args.sample_known_false_empty:
        if args.sample_known_false_empty < 1:
            parser.error("--sample-known-false-empty must be positive")
        result["known_false_empty_sampling"] = sample_prompt(
            args.output_dir,
            args.sample_known_false_empty,
            prompt_filename="h24.known-false-empty.prompt.txt",
            output_filename="h24.known-false-empty.default-samples.jsonl",
            condition="known_false_empty",
        )
    if args.sample_runtime:
        if args.sample_runtime < 1:
            parser.error("--sample-runtime must be positive")
        result["runtime_sampling"] = sample_prompt(
            args.output_dir,
            args.sample_runtime,
            prompt_filename="h24.runtime-replay.prompt.txt",
            output_filename="h24.runtime-replay.default-samples.jsonl",
            condition="runtime_replay_h24",
            max_tokens=args.runtime_max_tokens,
        )
    experiment_summary = summarize_existing_samples(args.output_dir)
    if experiment_summary:
        result["experiment_summary"] = experiment_summary
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
