#!/usr/bin/env python3
"""
Benchmark results evaluator for I3DP.
Parses output files and generates a formatted results table.
"""

import re
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Dict, List, Optional

from run_benchmarks import BENCHMARKS


@dataclass
class BenchmarkResult:
    """Parsed result from a benchmark output file."""

    name: str
    success: bool
    timeout: bool
    error: bool
    rounds: List[
        dict
    ]  # Each round: {'time': float, 'inv_count': int, 'ctis_eliminated': int}
    total_time: Optional[float] = None
    final_invariant: Optional[str] = None
    num_clauses: int = 0
    missing_output: bool = False


@dataclass(frozen=True)
class PaperBenchmarkSpec:
    """One fixed row in the paper-style benchmark table."""

    display_name: str
    benchmark_name: Optional[str] = None


# Mapping from output filename to display name (matching the release table)
NAME_MAPPING = {
    "Consensus": ("tla-consensus", "benchmarks/Consensus/Consensus.tla"),
    "TCommit": ("tla-tcommit", "benchmarks/TCommit/TCommit.tla"),
    "lockserver": ("i4-lock-server", "benchmarks/lockserver/lockserver.tla"),
    "quorum_leader_election": (
        "ex-quorum-leader-election",
        "benchmarks/quorum_leader_election/quorum_leader_election.tla",
    ),
    "toy_consensus_forall": (
        "pyv-toy-consensus-forall",
        "benchmarks/toy_consensus_forall/toy_consensus_forall.tla",
    ),
    "Simple": ("tla-simple", "benchmarks/Simple/Simple.tla"),
    "lockserv_automaton": (
        "ex-lockserv-automaton",
        "benchmarks/lockserv_automaton/lockserv_automaton.tla",
    ),
    "SimpleRegular": ("tla-simpleregular", "benchmarks/SimpleRegular/SimpleRegular.tla"),
    "sharded_kv": ("pyv-sharded-kv", "benchmarks/sharded_kv/sharded_kv.tla"),
    "lockserv": ("pyv-lockserv", "benchmarks/lockserv/lockserv.tla"),
    "TwoPhase": ("tla-twophase", "benchmarks/TwoPhase/TwoPhase.tla"),
    "learning_switch_i4": ("i4-learning-switch", "benchmarks/learning_switch_i4/learning_switch_i4.tla"),
    "simple_decentralized_lock": (
        "ex-simple-decentralized-lock",
        "benchmarks/simple_decentralized_lock/simple_decentralized_lock.tla",
    ),
    "two_phase_commit": ("i4-two-phase-commit", "benchmarks/two_phase_commit/two_phase_commit.tla"),
    "consensus_wo_decide": (
        "pyv-consensus-wo-decide",
        "benchmarks/consensus_wo_decide/consensus_wo_decide.tla",
    ),
    "consensus_forall": ("pyv-consensus-forall", "benchmarks/consensus_forall/consensus_forall.tla"),
    "learning_switch": ("pyv-learning-switch", "benchmarks/learning_switch/learning_switch.tla"),
    "sharded_kv_no_lost_keys": (
        "pyv-sharded-kv-no-lost-keys",
        "benchmarks/sharded_kv_no_lost_keys/sharded_kv_no_lost_keys.tla",
    ),
    "naive_consensus": ("ex-naive-consensus", "benchmarks/naive_consensus/naive_consensus.tla"),
    "client_server_ae": ("pyv-client-server-ae", "benchmarks/client_server_ae/client_server_ae.tla"),
    "simple_election": ("ex-simple-election", "benchmarks/simple_election/simple_election.tla"),
    "toy_consensus_epr": ("pyv-toy-consensus-epr", "benchmarks/toy_consensus_epr/toy_consensus_epr.tla"),
    "toy_consensus": ("ex-toy-consensus", "benchmarks/toy_consensus/toy_consensus.tla"),
    "client_server_db_ae": (
        "pyv-client-server-db-ae",
        "benchmarks/client_server_db_ae/client_server_db_ae.tla",
    ),
    "firewall": ("pyv-firewall", "benchmarks/firewall/firewall.tla"),
    "majorityset_leader_election": (
        "ex-majorityset-leader-election",
        "benchmarks/majorityset_leader_election/majorityset_leader_election.tla",
    ),
    "consensus_epr": ("pyv-consensus-epr", "benchmarks/consensus_epr/consensus_epr.tla"),
    "MongoLoglessDynamicRaft": ("mldr", "benchmarks/MongoLoglessDynamicRaft/MongoLoglessDynamicRaft.tla"),
    "paxos_epr": ("pyv-paxos-epr", "benchmarks/paxos_epr/paxos_epr.tla"),
}

BASE_DIR = Path(__file__).parent.resolve()
KNOWN_BENCHMARK_NAMES = {Path(spec).name for spec in BENCHMARKS}
ORDERED_BENCHMARK_NAMES = [Path(spec).name for spec in BENCHMARKS]
BENCHMARK_ORDER_INDEX = {
    name: index for index, name in enumerate(ORDERED_BENCHMARK_NAMES)
}


def strip_tla_comments(content: str) -> str:
    """Remove single-line TLA comments from a module body."""
    return re.sub(r"(?m)^\s*\\\*.*\n?", "", content)


def extract_operator_body(module_text: str, operator_name: str) -> Optional[str]:
    """Return the raw body text for a top-level TLA operator definition."""
    pattern = re.compile(
        rf"(?ms)^{re.escape(operator_name)}\s*==\s*(.+?)(?=^[A-Za-z0-9_']+\s*==|\Z)"
    )
    match = pattern.search(module_text)
    return match.group(1).strip() if match else None


def strip_leading_quantifier(expr: str) -> str:
    """Strip a leading quantified prefix so clause counting sees the quantified body."""
    stripped = expr.lstrip()
    if not stripped.startswith(("\\A", "\\E")):
        return stripped

    depth = 0
    angle_depth = 0
    for index, char in enumerate(stripped):
        next_two = stripped[index : index + 2]
        if next_two == "<<":
            angle_depth += 1
            continue
        if next_two == ">>" and angle_depth > 0:
            angle_depth -= 1
            continue
        if char in "([{":
            depth += 1
        elif char in ")]}" and depth > 0:
            depth -= 1
        elif char == ":" and depth == 0 and angle_depth == 0:
            return stripped[index + 1 :].strip()

    return stripped


def count_top_level_conjuncts(expr: str) -> int:
    """Count top-level conjunctions in a TLA expression."""
    stripped = strip_leading_quantifier(strip_tla_comments(expr)).strip()
    if not stripped:
        return 1

    lines = [line for line in stripped.splitlines() if line.strip()]
    conjunct_lines = []
    for line in lines:
        if line.lstrip().startswith("/\\"):
            indent = len(line) - len(line.lstrip())
            conjunct_lines.append(indent)
    if conjunct_lines:
        top_level_indent = min(conjunct_lines)
        if (
            top_level_indent == 0
            and any(indent > 0 for indent in conjunct_lines)
            and lines[0].lstrip().startswith("/\\")
        ):
            top_level_indent = min(indent for indent in conjunct_lines if indent > 0)
        return sum(
            1
            for index, line in enumerate(lines)
            if line.strip()
            and line.lstrip().startswith("/\\")
            and (
                (len(line) - len(line.lstrip())) == top_level_indent
                or ((len(line) - len(line.lstrip())) == 0 and index == 0)
            )
        )

    count = 1
    depth = 0
    angle_depth = 0
    index = 0
    while index < len(stripped):
        token = stripped[index : index + 2]
        if token == "<<":
            angle_depth += 1
            index += 2
            continue
        if token == ">>" and angle_depth > 0:
            angle_depth -= 1
            index += 2
            continue

        char = stripped[index]
        if char in "([{":
            depth += 1
        elif char in ")]}" and depth > 0:
            depth -= 1
        elif token == "/\\" and depth == 0 and angle_depth == 0:
            count += 1
            index += 2
            continue
        index += 1

    return count


@lru_cache(maxsize=None)
def get_safety_operator_name(name: str) -> str:
    """Return the standard safety operator name for a benchmark."""
    return "Safety"


@lru_cache(maxsize=None)
def get_safety_clause_count(name: str) -> int:
    """Count the benchmark's base safety clauses from the source TLA module."""
    tla_path = BASE_DIR / get_tla_file(name)
    if not tla_path.exists():
        return 1

    try:
        module_text = tla_path.read_text()
    except OSError:
        return 1

    body = extract_operator_body(module_text, get_safety_operator_name(name))
    if body is None:
        return 1
    return count_top_level_conjuncts(body)


def include_safety_property(inv_count: int, name: str) -> int:
    """Include the benchmark's base safety clauses in a reported invariant count."""
    return inv_count + get_safety_clause_count(name)


TYPEOK_CONJUNCT_PATTERN = re.compile(r"^[A-Za-z0-9_]*TypeOK[A-Za-z0-9_]*$")


def extract_final_invariant_block(content: str) -> Optional[str]:
    """Extract the final printed invariant block from a successful run."""
    match = re.search(
        r"Inductive invariant found!\n(?P<block>IndAuto\s*==\n(?:[ \t]*/\\.*(?:\n|$))*)",
        content,
    )
    if match is None:
        return None
    return match.group("block").strip()


def extract_top_level_conjuncts(expr: str) -> List[str]:
    """Split a printed conjunction block into top-level conjunct strings."""
    stripped = strip_tla_comments(expr).strip()
    if not stripped:
        return []

    lines = [line for line in stripped.splitlines() if line.strip()]
    conjunct_line_indents = [
        len(line) - len(line.lstrip())
        for line in lines
        if line.lstrip().startswith("/\\")
    ]
    top_level_indent: Optional[int] = None
    if conjunct_line_indents:
        top_level_indent = min(conjunct_line_indents)
        if (
            top_level_indent == 0
            and any(indent > 0 for indent in conjunct_line_indents)
            and lines[0].lstrip().startswith("/\\")
        ):
            top_level_indent = min(
                indent for indent in conjunct_line_indents if indent > 0
            )

    conjuncts: List[str] = []
    current: List[str] = []

    for index, line in enumerate(lines):
        stripped_line = line.lstrip()
        indent = len(line) - len(stripped_line)
        if stripped_line.startswith("/\\"):
            if top_level_indent is None or indent == top_level_indent or (
                indent == 0 and index == 0
            ):
                if current:
                    conjuncts.append("\n".join(current).strip())
                current = [stripped_line[2:].strip()]
                continue

        if current:
            current.append(stripped_line)
        else:
            current = [stripped_line]

    if current:
        conjuncts.append("\n".join(current).strip())
    return conjuncts


def get_final_output_clause_count(name: str, content: str) -> Optional[int]:
    """Count final invariant clauses from the printed IndAuto block."""
    final_block = extract_final_invariant_block(content)
    if final_block is None:
        return None

    body = extract_operator_body(final_block, "IndAuto")
    if body is None:
        return None

    strengthening_count = 0
    for conjunct in extract_top_level_conjuncts(body):
        head = conjunct.splitlines()[0].strip()
        if TYPEOK_CONJUNCT_PATTERN.fullmatch(head):
            continue
        if head == "Safety":
            continue
        strengthening_count += 1

    return include_safety_property(strengthening_count, name)


def parse_time(time_str: str) -> Optional[float]:
    """Parse time string like '1.22s' to float."""
    try:
        return float(time_str.replace("s", "").replace(" ", ""))
    except ValueError:
        return None


def should_include_output_file(filepath: Path) -> bool:
    """Return True if this output file should be included in evaluation."""
    return filepath.stem in KNOWN_BENCHMARK_NAMES


def get_output_dir(output_dir: Path) -> Path:
    """Resolve the directory that directly contains benchmark .out files."""
    benchmark_dir = output_dir / "benchmarks"
    if benchmark_dir.exists():
        return benchmark_dir
    return output_dir


def collect_output_files(output_dir: Path) -> List[Path]:
    """Collect release benchmark .out files from the output directory."""
    benchmark_dir = get_output_dir(output_dir)
    if not benchmark_dir.exists():
        return []
    return sorted(
        filepath
        for filepath in benchmark_dir.glob("*.out")
        if should_include_output_file(filepath)
    )


def parse_output_text(
    content: str,
    benchmark_name: str,
) -> BenchmarkResult:
    """Parse one benchmark output payload."""
    name = benchmark_name
    # Check for timeout/error
    timeout = re.search(r"(?m)^TIMEOUT(?!_SECONDS)(?:\b|:)", content) is not None
    error = "ERROR:" in content and not timeout
    invariant_found = (
        "Inductive invariant found!" in content
        or "REALLY DONE! Final invariant appears likely to be inductive!" in content
        or "No initial CTIs found. Marking invariant as inductive and exiting." in content
    )
    success = invariant_found and not timeout and not error

    rounds = []

    # Pattern: "Found X / Y candidate invariants satisfied in Zs."
    inv_pattern = r"Found (\d+) / (\d+) candidate invariants satisfied in ([\d.]+)s"

    # Pattern: "CTIs: X/Y eliminated"
    cti_pattern = r"CTIs:\s*(\d+)/(\d+)\s*eliminated"

    # Find all matches
    inv_matches = re.findall(inv_pattern, content)
    cti_matches = re.findall(cti_pattern, content)

    for i, inv_match in enumerate(inv_matches):
        total_candidates = int(inv_match[0])
        time_val = parse_time(inv_match[2])

        ctis_eliminated = 0
        if i < len(cti_matches):
            ctis_eliminated = int(cti_matches[i][0])

        rounds.append(
            {
                "time": time_val,
                "inv_count": include_safety_property(total_candidates, name),
                "ctis_eliminated": ctis_eliminated,
            }
        )

    # Find final invariant if present (including partial from timeout)
    final_inv = None
    num_clauses = 0

    final_invariant_block = extract_final_invariant_block(content)
    if success:
        final_clause_count = get_final_output_clause_count(name, content)
        if final_clause_count is not None:
            num_clauses = final_clause_count

    if final_invariant_block is not None:
        final_inv = (
            final_invariant_block[:100] + "..."
            if len(final_invariant_block) > 100
            else final_invariant_block
        )
    elif num_clauses > 0:
        partial_pattern = r"(StrConj_\d+ == .+?)(?=\nStrConj_|\n===|\n\n|$)"
        matches = re.findall(partial_pattern, content, re.DOTALL)
        if matches:
            final_inv = "\n".join(matches[:5])
            if len(matches) > 5:
                final_inv += f"\n... and {len(matches) - 5} more"

    # Parse total wall-clock time
    total_time_match = re.search(
        r"(?:Total time:\s*([\d.]+)s|Total duration:\s*([\d.]+)\s*secs?\.)",
        content,
    )
    total_time = (
        float(total_time_match.group(1) or total_time_match.group(2))
        if total_time_match
        else sum(r["time"] or 0 for r in rounds)
    )

    return BenchmarkResult(
        name=name,
        success=success,
        timeout=timeout,
        error=error,
        rounds=rounds,
        total_time=total_time,
        final_invariant=final_inv,
        num_clauses=num_clauses,
    )


def parse_output_file(filepath: Path) -> BenchmarkResult:
    """Parse a single benchmark output file."""
    return parse_output_text(filepath.read_text(), filepath.stem)


def create_missing_output_result(name: str) -> BenchmarkResult:
    """Create a placeholder result when no output file exists."""
    return BenchmarkResult(
        name=name,
        success=False,
        timeout=False,
        error=False,
        rounds=[],
        total_time=None,
        final_invariant=None,
        num_clauses=0,
        missing_output=True,
    )


def add_missing_benchmark_results(
    results: List[BenchmarkResult],
) -> List[BenchmarkResult]:
    """Add placeholder rows for release benchmarks without output files."""
    existing_names = {result.name for result in results}
    missing_names = sorted(KNOWN_BENCHMARK_NAMES - existing_names)
    if not missing_names:
        return results
    return results + [create_missing_output_result(name) for name in missing_names]


def get_display_name(name: str) -> str:
    """Get the display name from mapping or generate one."""
    if name in NAME_MAPPING:
        return NAME_MAPPING[name][0]
    return name.replace("_", "-").lower()


def get_tla_file(name: str) -> str:
    """Get the TLA+ file path from mapping."""
    if name in NAME_MAPPING:
        return NAME_MAPPING[name][1]
    return f"benchmarks/{name}/{name}.tla"


def format_paper_time_value(value: float) -> str:
    """Render a paper-table time cell using rounded wall-clock seconds."""
    return str(int(round(value)))


def format_paper_inv_value(value: Optional[int]) -> str:
    """Render a paper-table invariant-count cell."""
    return "--" if value is None else str(value)


def get_i3dp_paper_cells(result: Optional[BenchmarkResult]) -> tuple[str, str]:
    """Render paper-table cells for one I3DP benchmark row."""
    if result is None or result.missing_output:
        return "n/a", "n/a"
    if result.timeout:
        return "TO", format_paper_inv_value(result.num_clauses or None)
    if result.error:
        return "err", format_paper_inv_value(result.num_clauses or None)
    if not result.success:
        return "fail", format_paper_inv_value(result.num_clauses or None)
    if result.total_time is None:
        return "--", format_paper_inv_value(result.num_clauses or None)
    return format_paper_time_value(result.total_time), format_paper_inv_value(result.num_clauses)


PAPER_TABLE_SPECS = [
    PaperBenchmarkSpec("tla-consensus", benchmark_name="Consensus"),
    PaperBenchmarkSpec("tla-tcommit", benchmark_name="TCommit"),
    PaperBenchmarkSpec("i4-lock-server", benchmark_name="lockserver"),
    PaperBenchmarkSpec("ex-quorum-leader-election", benchmark_name="quorum_leader_election"),
    PaperBenchmarkSpec("pyv-toy-consensus-forall", benchmark_name="toy_consensus_forall"),
    PaperBenchmarkSpec("tla-simple", benchmark_name="Simple"),
    PaperBenchmarkSpec("ex-lockserv-automaton", benchmark_name="lockserv_automaton"),
    PaperBenchmarkSpec("tla-simpleregular", benchmark_name="SimpleRegular"),
    PaperBenchmarkSpec("pyv-sharded-kv", benchmark_name="sharded_kv"),
    PaperBenchmarkSpec("pyv-lockserv", benchmark_name="lockserv"),
    PaperBenchmarkSpec("tla-twophase", benchmark_name="TwoPhase"),
    PaperBenchmarkSpec("i4-learning-switch", benchmark_name="learning_switch_i4"),
    PaperBenchmarkSpec("ex-simple-decentralized-lock", benchmark_name="simple_decentralized_lock"),
    PaperBenchmarkSpec("i4-two-phase-commit", benchmark_name="two_phase_commit"),
    PaperBenchmarkSpec("pyv-consensus-wo-decide", benchmark_name="consensus_wo_decide"),
    PaperBenchmarkSpec("pyv-consensus-forall", benchmark_name="consensus_forall"),
    PaperBenchmarkSpec("pyv-learning-switch", benchmark_name="learning_switch"),
    PaperBenchmarkSpec("pyv-sharded-kv-no-lost-keys", benchmark_name="sharded_kv_no_lost_keys"),
    PaperBenchmarkSpec("ex-naive-consensus", benchmark_name="naive_consensus"),
    PaperBenchmarkSpec("pyv-client-server-ae", benchmark_name="client_server_ae"),
    PaperBenchmarkSpec("ex-simple-election", benchmark_name="simple_election"),
    PaperBenchmarkSpec("pyv-toy-consensus-epr", benchmark_name="toy_consensus_epr"),
    PaperBenchmarkSpec("ex-toy-consensus", benchmark_name="toy_consensus"),
    PaperBenchmarkSpec("pyv-client-server-db-ae", benchmark_name="client_server_db_ae"),
    PaperBenchmarkSpec("pyv-firewall", benchmark_name="firewall"),
    PaperBenchmarkSpec("ex-majorityset-leader-election", benchmark_name="majorityset_leader_election"),
    PaperBenchmarkSpec("pyv-consensus-epr", benchmark_name="consensus_epr"),
    PaperBenchmarkSpec("mldr", benchmark_name="MongoLoglessDynamicRaft"),
    PaperBenchmarkSpec("pyv-paxos-epr", benchmark_name="paxos_epr"),
]

PAPER_BENCHMARK_ORDER_INDEX = {
    spec.benchmark_name: index
    for index, spec in enumerate(PAPER_TABLE_SPECS)
    if spec.benchmark_name is not None
}


def order_results(results: List[BenchmarkResult]) -> List[BenchmarkResult]:
    """Return results in the fixed release benchmark order."""
    return sorted(
        results,
        key=lambda r: (
            PAPER_BENCHMARK_ORDER_INDEX.get(r.name, len(PAPER_BENCHMARK_ORDER_INDEX)),
            BENCHMARK_ORDER_INDEX.get(r.name, 999),
            r.name,
        ),
    )


def generate_paper_table(
    results: List[BenchmarkResult],
    primary_label: str = "I3DP",
) -> str:
    """Generate a fixed-order paper-style benchmark table."""
    lines = []
    result_by_name = {result.name: result for result in results}

    lines.append(
        f"{'':<39}{primary_label:>11}"
    )
    lines.append(
        f"{'No.':<4} {'Protocol':<32} {'Time':>6} {'Inv':>4}"
    )
    lines.append("-" * len(lines[-1]))

    for index, spec in enumerate(PAPER_TABLE_SPECS, 1):
        i3dp_result = (
            result_by_name.get(spec.benchmark_name) if spec.benchmark_name is not None else None
        )
        i3dp_time, i3dp_inv = get_i3dp_paper_cells(i3dp_result)

        lines.append(
            f"{index:>3}. {spec.display_name:<30}"
            f"  {i3dp_time:>6} {i3dp_inv:>4}"
        )

    return "\n".join(lines)


def _group_stats(group: List[BenchmarkResult]) -> Dict[str, object]:
    """Compute pass/timeout/error/fail counts and average time for a group."""
    passed = [r for r in group if r.success and not r.timeout and not r.error]
    return {
        "total": len(group),
        "passed": len(passed),
        "timeout": sum(1 for r in group if r.timeout),
        "errors": sum(1 for r in group if r.error and not r.timeout),
        "missing": sum(1 for r in group if r.missing_output),
        "failed": sum(
            1
            for r in group
            if not r.success and not r.timeout and not r.error and not r.missing_output
        ),
        "avg_time": (
            sum(r.total_time or 0 for r in passed) / len(passed) if passed else 0.0
        ),
    }


def generate_summary(results: List[BenchmarkResult], primary_label: str = "I3DP") -> str:
    """Generate a summary of the release benchmark results."""
    all_stats = _group_stats(results)
    lines = []
    lines.append("=" * 60)
    lines.append(f"BENCHMARK EVALUATION SUMMARY ({primary_label})")
    lines.append("=" * 60)
    lines.append(f"Total: {all_stats['total']}")
    lines.append("")
    lines.append(f"  Passed:  {all_stats['passed']}")
    lines.append(f"  Timeout: {all_stats['timeout']}")
    lines.append(f"  Errors:  {all_stats['errors']}")
    lines.append(f"  Missing: {all_stats['missing']}")
    lines.append(f"  Failed:  {all_stats['failed']}")
    lines.append(f"  Avg time (passed): {all_stats['avg_time']:.2f}s")
    lines.append("")
    lines.append(f"  Overall passed: {all_stats['passed']} / {all_stats['total']}")
    lines.append(f"  Overall avg time (passed): {all_stats['avg_time']:.2f}s")
    lines.append("=" * 60)

    return "\n".join(lines)


def generate_detailed_report(
    results: List[BenchmarkResult], primary_label: str = "I3DP"
) -> str:
    """Generate a detailed report with all benchmark information."""
    lines = []
    lines.append(f"# {primary_label} Benchmark Evaluation Results")
    lines.append("")
    lines.append("## Results Table")
    lines.append("")
    lines.append("```")
    lines.append(generate_paper_table(results, primary_label=primary_label))
    lines.append("```")
    lines.append("")
    lines.append("## Legend")
    lines.append("- **TO**: Timeout")
    lines.append("- **err**: Error")
    lines.append("- **no output**: No output file found")
    lines.append("- **fail**: Failed (no inductive invariant found)")
    lines.append("- Empty: Not reached this round/iteration")
    lines.append("")
    lines.append("## Detailed Results")
    lines.append("")

    for result in order_results(results):
        display_name = get_display_name(result.name)
        tla_file = get_tla_file(result.name)

        lines.append(f"### {display_name}")
        lines.append(f"- TLA+ File: `{tla_file}`")
        if result.missing_output:
            lines.append("- Status: no output")
        else:
            lines.append(
                f"- Status: {'PASS' if result.success and not result.timeout else 'FAIL'}"
            )
        if result.missing_output:
            lines.append("- Result: no output")
        elif result.timeout:
            lines.append("- Result: TIMEOUT")
        elif result.error:
            lines.append("- Result: ERROR")
        lines.append(f"- Rounds completed: {len(result.rounds)}")

        if result.rounds:
            lines.append("- Round Details:")
            for i, r in enumerate(result.rounds, 1):
                time_str = f"{r['time']:.2f}s" if r["time"] else "N/A"
                lines.append(
                    f"  - Round {i}: {r['inv_count']} invariants in {time_str}"
                )

        if result.final_invariant:
            lines.append(f"- Final Invariant: `{result.final_invariant}`")

        lines.append("")

    return "\n".join(lines)


def main():
    """Main entry point."""
    import argparse

    parser = argparse.ArgumentParser(description="Evaluate I3DP benchmark results")
    parser.add_argument(
        "--output-dir",
        type=str,
        default="outputs",
        help="Directory containing .out files",
    )
    parser.add_argument(
        "--format",
        type=str,
        choices=["table", "paper-table", "summary", "markdown"],
        default="table",
        help="Output format",
    )
    parser.add_argument(
        "--primary-label",
        type=str,
        default="I3DP",
        help="Label for the primary result column.",
    )
    args = parser.parse_args()

    output_dir = Path(args.output_dir)
    if not output_dir.is_absolute():
        output_dir = BASE_DIR / output_dir
    output_dir = output_dir.resolve()

    benchmark_dir = get_output_dir(output_dir)
    if not benchmark_dir.exists():
        print("Error: Output directory does not exist:")
        print(f"  - {benchmark_dir}")
        return 1

    out_files = collect_output_files(output_dir)
    if not out_files:
        print(f"No .out files found in: {benchmark_dir}")
        return 1

    print(f"Found {len(out_files)} benchmark output files")

    results = []
    for out_file in out_files:
        result = parse_output_file(out_file)
        results.append(result)
    results = add_missing_benchmark_results(results)

    # Generate output based on format
    if args.format in ("table", "paper-table"):
        print(generate_paper_table(results, primary_label=args.primary_label))
    elif args.format == "summary":
        print(generate_summary(results, primary_label=args.primary_label))
    elif args.format == "markdown":
        print(generate_detailed_report(results, primary_label=args.primary_label))

    return 0


if __name__ == "__main__":
    exit(main())
