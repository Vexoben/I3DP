#!/usr/bin/env python3
"""
Benchmark runner for I3DP.
Runs i3dp_cli.py on the release benchmark suite by default.
Reads the latest result from outputs/<suite>/{benchmark_name}.out,
which is written by i3dp_cli.py, and keeps the latest successful backup.
"""

import os
import random
import re
import shlex
import signal
import subprocess
import sys
import threading
from dataclasses import dataclass
from pathlib import Path
from typing import List, Optional

# Configuration
TIMEOUT_SECONDS: Optional[int] = 600
BASE_DIR = Path(__file__).parent


def resolve_output_dir(path: str | Path) -> Path:
    """Resolve an output root relative to the project directory."""
    output_dir = Path(path).expanduser()
    if not output_dir.is_absolute():
        output_dir = BASE_DIR / output_dir
    return output_dir.resolve()


OUTPUT_DIR = resolve_output_dir(os.environ.get("I3DP_OUTPUT_DIR", "outputs"))
I3DP_CLI = BASE_DIR / "i3dp_cli.py"
MONGODB_BENCHMARK = "benchmarks/MongoLoglessDynamicRaft/MongoLoglessDynamicRaft"

# Release benchmark suite.
BENCHMARKS = [
    "benchmarks/Consensus/Consensus",
    "benchmarks/TCommit/TCommit",
    "benchmarks/lockserver/lockserver",
    "benchmarks/Simple/Simple",
    "benchmarks/SimpleRegular/SimpleRegular",
    "benchmarks/quorum_leader_election/quorum_leader_election",
    "benchmarks/toy_consensus/toy_consensus",
    "benchmarks/sharded_kv_no_lost_keys/sharded_kv_no_lost_keys",
    "benchmarks/toy_consensus_forall/toy_consensus_forall",
    "benchmarks/toy_consensus_epr/toy_consensus_epr",
    "benchmarks/lockserv_automaton/lockserv_automaton",
    "benchmarks/simple_election/simple_election",
    "benchmarks/lockserv/lockserv",
    "benchmarks/firewall/firewall",
    "benchmarks/naive_consensus/naive_consensus",
    "benchmarks/TwoPhase/TwoPhase",
    "benchmarks/simple_decentralized_lock/simple_decentralized_lock",
    "benchmarks/client_server_ae/client_server_ae",
    "benchmarks/majorityset_leader_election/majorityset_leader_election",
    "benchmarks/two_phase_commit/two_phase_commit",
    "benchmarks/consensus_wo_decide/consensus_wo_decide",
    "benchmarks/consensus_forall/consensus_forall",
    "benchmarks/consensus_epr/consensus_epr",
    "benchmarks/sharded_kv/sharded_kv",
    "benchmarks/client_server_db_ae/client_server_db_ae",
    "benchmarks/learning_switch/learning_switch",
    "benchmarks/learning_switch_i4/learning_switch_i4",
    "benchmarks/paxos_epr/paxos_epr",
    MONGODB_BENCHMARK,
]

BENCHMARK_NAME_ALIASES = {name.split("/")[-1]: name for name in BENCHMARKS}

# Per-benchmark timeout overrides (seconds). Benchmarks not listed use TIMEOUT_SECONDS.
BENCHMARK_TIMEOUTS: dict[str, int] = {
    MONGODB_BENCHMARK: 7200,
    "benchmarks/TwoPhase/TwoPhase": 600,
    "benchmarks/paxos_epr/paxos_epr": 7200,
}

# Historical runtime estimates from the 2026-03-10 batch ordering request.
BENCHMARK_ESTIMATED_SECONDS: dict[str, int] = {
    "benchmarks/Consensus/Consensus": 1,
    "benchmarks/TCommit/TCommit": 1,
    "benchmarks/lockserver/lockserver": 60,
    "benchmarks/Simple/Simple": 50,
    "benchmarks/SimpleRegular/SimpleRegular": 45,
    "benchmarks/toy_consensus/toy_consensus": 34,
    "benchmarks/quorum_leader_election/quorum_leader_election": 41,
    "benchmarks/firewall/firewall": 35,
    "benchmarks/simple_decentralized_lock/simple_decentralized_lock": 35,
    "benchmarks/majorityset_leader_election/majorityset_leader_election": 40,
    "benchmarks/toy_consensus_forall/toy_consensus_forall": 42,
    "benchmarks/simple_election/simple_election": 46,
    "benchmarks/naive_consensus/naive_consensus": 55,
    "benchmarks/toy_consensus_epr/toy_consensus_epr": 91,
    "benchmarks/lockserv/lockserv": 90,
    "benchmarks/lockserv_automaton/lockserv_automaton": 92,
    "benchmarks/consensus_wo_decide/consensus_wo_decide": 92,
    "benchmarks/sharded_kv/sharded_kv": 117,
    "benchmarks/consensus_epr/consensus_epr": 122,
    "benchmarks/client_server_ae/client_server_ae": 153,
    "benchmarks/TwoPhase/TwoPhase": 165,
    "benchmarks/two_phase_commit/two_phase_commit": 171,
    "benchmarks/sharded_kv_no_lost_keys/sharded_kv_no_lost_keys": 188,
    "benchmarks/client_server_db_ae/client_server_db_ae": 198,
    "benchmarks/learning_switch/learning_switch": 315,
    "benchmarks/consensus_forall/consensus_forall": 383,
    "benchmarks/learning_switch_i4/learning_switch_i4": 434,
    "benchmarks/paxos_epr/paxos_epr": 1806,
    MONGODB_BENCHMARK: 4525,
}

# Command template matches launch.json args
CMD_TEMPLATE = [
    sys.executable,
    str(I3DP_CLI),
    "--spec",
    "{name}",
    "--status-ui",
    "off",
]
_MACOS_MALLOC_STACK_LOGGING_NOISE = (
    "MallocStackLogging: can't turn off malloc stack logging because it was not enabled."
)


def _strip_macos_malloc_stack_logging_env(env: dict[str, str]) -> None:
    """Remove macOS malloc stack logging toggles from a process environment."""
    for key in tuple(env):
        if key.startswith("MallocStackLogging"):
            env.pop(key, None)


_strip_macos_malloc_stack_logging_env(os.environ)

RETURN_CODE_PATTERN = re.compile(r"=== RETURN CODE: (-?\d+) ===")
SUCCESS_MARKERS = (
    "Inductive invariant found!",
    "REALLY DONE! Final invariant appears likely to be inductive!",
    "No initial CTIs found. Marking invariant as inductive and exiting.",
)
FAILURE_SUMMARY_PREFIXES = (
    "ERROR:",
    "TLC failed:",
    "TLC fatal error:",
    "Unexpected invariant-check exit code",
    "Spec configuration file not found:",
    "TIMEOUT after",
    "Interrupted by user.",
    "Inductive invariant NOT found.",
)


@dataclass(frozen=True)
class OutputOutcome:
    """High-level status plus detailed reason parsed from one benchmark .out."""

    status: str
    detail: str
    summary: str
    return_code: Optional[int]


def get_return_code(content: str) -> Optional[int]:
    """Extract the subprocess return code recorded in an output file."""
    matches = RETURN_CODE_PATTERN.findall(content)
    if not matches:
        return None
    return int(matches[-1])


def parse_output_outcome(content: str) -> OutputOutcome:
    """Parse a benchmark .out payload into a status, detail, and summary."""
    lines = [line.strip() for line in content.splitlines() if line.strip()]
    return_code = get_return_code(content)
    has_timeout = "TIMEOUT" in content
    has_interrupted = "=== INTERRUPTED ===" in content or "Interrupted by user." in content
    has_error = (
        "=== ERROR ===" in content
        or "ERROR:" in content
        or "TLC failed:" in content
        or "TLC fatal error:" in content
        or "Unexpected invariant-check exit code" in content
        or "Spec configuration file not found:" in content
    )
    has_traceback = "Traceback (most recent call last):" in content
    has_not_found = "Inductive invariant NOT found." in content
    has_success = any(marker in content for marker in SUCCESS_MARKERS)

    if has_timeout:
        for line in lines:
            if line.startswith("TIMEOUT"):
                return OutputOutcome("timeout", "timeout", line, return_code)
        return OutputOutcome("timeout", "timeout", "TIMEOUT marker detected.", return_code)

    if (
        has_success
        and not has_interrupted
        and not has_error
        and not has_traceback
        and not has_not_found
        and return_code in (None, 0)
    ):
        return OutputOutcome("success", "success", "", return_code)

    if has_interrupted:
        for line in lines:
            if line.startswith("Interrupted by user."):
                return OutputOutcome("abnormal", "interrupted", line, return_code)
        return OutputOutcome("abnormal", "interrupted", "Interrupted by user.", return_code)

    for prefix in FAILURE_SUMMARY_PREFIXES:
        for line in lines:
            if line.startswith(prefix):
                detail = "error"
                if prefix == "Inductive invariant NOT found.":
                    detail = "not_found"
                return OutputOutcome("abnormal", detail, line, return_code)

    if has_traceback:
        for line in reversed(lines):
            if line.startswith(("Traceback ", 'File "', "=== RETURN CODE:")):
                continue
            return OutputOutcome("abnormal", "traceback", f"Python traceback: {line}", return_code)
        return OutputOutcome("abnormal", "traceback", "Python traceback detected.", return_code)

    if return_code not in (None, 0):
        return OutputOutcome(
            "abnormal",
            "return_code",
            f"Process exited with return code {return_code}",
            return_code,
        )

    return OutputOutcome(
        "abnormal",
        "unknown",
        "Output did not contain a recognized success marker.",
        return_code,
    )


def is_successful_output_content(content: str) -> bool:
    """Return True when output indicates an inductive invariant was found."""
    return parse_output_outcome(content).status == "success"


def is_timeout_output_content(content: str) -> bool:
    """Return True when output indicates the benchmark timed out."""
    return parse_output_outcome(content).status == "timeout"


def classify_output_content(content: str) -> str:
    """Classify a benchmark output as success, timeout, or abnormal."""
    return parse_output_outcome(content).status


def summarize_output_content(content: str) -> str:
    """Return a short summary for a non-success benchmark result."""
    return parse_output_outcome(content).summary


def format_debug_command(name: str, seed: int) -> str:
    """Return a shell-safe debug command for reproducing one benchmark run."""
    cmd = [arg.format(name=name) for arg in CMD_TEMPLATE]
    cmd.extend(["--seed", str(seed), "--debug", "--trace-tlc", "--no-cleanup"])
    return " ".join(shlex.quote(arg) for arg in cmd)


def resolve_timeout(name: str, default_timeout: Optional[int]) -> Optional[int]:
    """Return the effective timeout for one benchmark."""
    if default_timeout is None:
        return None
    return BENCHMARK_TIMEOUTS.get(name, default_timeout)


def get_output_file(name: str) -> Path:
    """Return the benchmark output path inside outputs/benchmarks/."""
    spec = Path(name)
    spec_name = spec.name
    return OUTPUT_DIR / "benchmarks" / f"{spec_name}.out"


def read_existing_output(name: str) -> Optional[str]:
    """Read output content from the current output path."""
    output_file = get_output_file(name)
    if not output_file.exists():
        return None
    return output_file.read_text()


def get_failed_output_length(name: str) -> Optional[int]:
    """Return the current failed-output length for a benchmark, if available."""
    content = read_existing_output(name)
    if content is None:
        return None
    if classify_output_content(content) == "success":
        return None
    return len(content)


def get_output_backup_file(name: str) -> Path:
    """Return the single successful-output backup path."""
    output_file = get_output_file(name)
    return output_file.with_name(f"{output_file.stem}.success{output_file.suffix}.bak")


def update_success_output_backup(name: str, content: str) -> None:
    """Refresh the successful-output backup when a run succeeds."""
    if not is_successful_output_content(content):
        return

    backup_file = get_output_backup_file(name)
    backup_file.write_text(content)
    print(f"Updated successful output backup: {backup_file}")


def _stream_pipe(
    pipe,
    stream_name: str,
    buffer: list[str],
    console_handle=None,
) -> None:
    """Collect subprocess output and optionally mirror it to the console."""
    wrote_header = False
    try:
        for line in iter(pipe.readline, ""):
            if (
                stream_name == "STDERR"
                and _MACOS_MALLOC_STACK_LOGGING_NOISE in line
            ):
                continue
            buffer.append(line)
            if console_handle is not None:
                if not wrote_header:
                    console_handle.write(f"=== {stream_name} ===\n")
                    console_handle.flush()
                    wrote_header = True
                console_handle.write(line)
                console_handle.flush()
    finally:
        pipe.close()


def _write_fallback_output(
    output_file: Path,
    *,
    stdout_text: str,
    stderr_text: str,
    return_code: Optional[int] = None,
    marker_name: Optional[str] = None,
    marker_text: Optional[str] = None,
) -> str:
    """Write a minimal benchmark .out file when i3dp_cli.py did not finish one."""
    output_file.parent.mkdir(parents=True, exist_ok=True)
    content = f"=== STDOUT ===\n{stdout_text}"
    if stdout_text and not stdout_text.endswith("\n"):
        content += "\n"
    content += "\n=== STDERR ===\n"
    content += stderr_text
    if stderr_text and not stderr_text.endswith("\n"):
        content += "\n"
    if marker_name is not None and marker_text is not None:
        content += f"\n=== {marker_name} ===\n{marker_text}\n"
    if return_code is not None:
        content += f"\n=== RETURN CODE: {return_code} ===\n"
    output_file.write_text(content)
    return content


def _append_output_marker(output_file: Path, marker_name: str, marker_text: str) -> str:
    """Append a timeout or interruption marker to an existing benchmark .out file."""
    with output_file.open("a", encoding="utf-8") as handle:
        handle.write(f"\n=== {marker_name} ===\n{marker_text}\n")
    return output_file.read_text()


def _stream_buffer_text(stream, buffered_text: str) -> str:
    """Recover buffered stream text from a test double when the reader thread saw nothing."""
    if buffered_text:
        return buffered_text
    getvalue = getattr(stream, "getvalue", None)
    if callable(getvalue):
        return getvalue()
    return buffered_text


def _terminate_process(process: subprocess.Popen[str]) -> None:
    """Stop a benchmark subprocess and any children it launched."""
    poll = getattr(process, "poll", None)
    if callable(poll) and poll() is not None:
        return

    if os.name == "posix" and hasattr(process, "pid"):
        for sig in (signal.SIGTERM, signal.SIGKILL):
            try:
                os.killpg(process.pid, sig)
            except ProcessLookupError:
                return
            try:
                process.wait(timeout=5)
                return
            except subprocess.TimeoutExpired:
                continue
        return

    terminate = getattr(process, "terminate", None)
    if callable(terminate):
        terminate()
    else:
        kill = getattr(process, "kill", None)
        if callable(kill):
            kill()
        return
    try:
        process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        kill = getattr(process, "kill", None)
        if callable(kill):
            kill()
        process.wait()


def run_benchmark(
    name: str,
    timeout: Optional[int] = TIMEOUT_SECONDS,
    seed: Optional[int] = None,
    live_output: bool = False,
    llm_model: Optional[str] = None,
    llm_record: Optional[str] = None,
    llm_replay: Optional[str] = None,
    tlc: bool = False,
) -> tuple[bool, str, str]:
    """Run a single benchmark and return (success, stdout, stderr)."""
    cmd = [arg.format(name=name) for arg in CMD_TEMPLATE]

    # Use random seed if none provided
    actual_seed = seed if seed is not None else random.randint(1, 999999)
    if llm_replay is None:
        cmd.extend(["--seed", str(actual_seed)])
    if llm_model is not None:
        cmd.extend(["--llm_model", llm_model])
    if llm_record is not None:
        cmd.extend(["--llm-record", llm_record])
    if llm_replay is not None:
        cmd.extend(["--llm-replay", llm_replay])
    if tlc:
        cmd.append("--all_tlc")
    print(f"Seed: {'from replay log' if llm_replay is not None else actual_seed}")

    output_file = get_output_file(name)
    output_file.parent.mkdir(parents=True, exist_ok=True)

    print(f"\n{'='*60}")
    print(f"Running: {name}")
    print(f"Command: {' '.join(cmd)}")
    print(f"Timeout: {'none' if timeout is None else f'{timeout}s'}")
    print(f"Output: {output_file}")
    print(f"{'='*60}")

    try:
        preexisting_output = output_file.read_text() if output_file.exists() else None
        stdout_buffer: list[str] = []
        stderr_buffer: list[str] = []
        env = dict(os.environ)
        _strip_macos_malloc_stack_logging_env(env)
        env["I3DP_OUTPUT_DIR"] = str(OUTPUT_DIR)
        env["PYTHONUNBUFFERED"] = "1"
        if env.get("I3DP_LLM_PROVIDER", "").strip().lower() == "claude-code":
            env.setdefault(
                "I3DP_CLAUDE_USAGE_LOG",
                str(output_file.with_suffix(".claude-usage.jsonl")),
            )

        process = subprocess.Popen(
            cmd,
            cwd=BASE_DIR,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
            env=env,
            start_new_session=os.name == "posix",
        )
        preloaded_stdout = _stream_buffer_text(process.stdout, "")
        preloaded_stderr = _stream_buffer_text(process.stderr, "")
        stdout_thread = threading.Thread(
            target=_stream_pipe,
            args=(
                process.stdout,
                "STDOUT",
                stdout_buffer,
                sys.stdout if live_output else None,
            ),
        )
        stderr_thread = threading.Thread(
            target=_stream_pipe,
            args=(
                process.stderr,
                "STDERR",
                stderr_buffer,
                sys.stderr if live_output else None,
            ),
        )
        stdout_thread.start()
        stderr_thread.start()
        try:
            if timeout is None:
                return_code = process.wait()
            else:
                return_code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            _terminate_process(process)
            stdout_thread.join()
            stderr_thread.join()
            timeout_msg = f"TIMEOUT after {timeout}s"
            stdout_text = "".join(stdout_buffer) or preloaded_stdout
            stderr_text = "".join(stderr_buffer) or preloaded_stderr
            current_output = output_file.read_text() if output_file.exists() else None
            if current_output is None or current_output == preexisting_output:
                output_content = _write_fallback_output(
                    output_file,
                    stdout_text=stdout_text,
                    stderr_text=stderr_text,
                    marker_name="TIMEOUT",
                    marker_text=timeout_msg,
                )
            else:
                output_content = _append_output_marker(output_file, "TIMEOUT", timeout_msg)
            update_success_output_backup(name, output_content)
            return False, stdout_text, timeout_msg
        except KeyboardInterrupt:
            _terminate_process(process)
            stdout_thread.join()
            stderr_thread.join()
            interrupt_msg = "Interrupted by user."
            stdout_text = "".join(stdout_buffer) or preloaded_stdout
            stderr_text = "".join(stderr_buffer) or preloaded_stderr
            current_output = output_file.read_text() if output_file.exists() else None
            if current_output is None or current_output == preexisting_output:
                _write_fallback_output(
                    output_file,
                    stdout_text=stdout_text,
                    stderr_text=stderr_text,
                    marker_name="INTERRUPTED",
                    marker_text=interrupt_msg,
                )
            else:
                _append_output_marker(output_file, "INTERRUPTED", interrupt_msg)
            raise

        stdout_thread.join()
        stderr_thread.join()

        result_stdout = "".join(stdout_buffer) or preloaded_stdout
        result_stderr = "".join(stderr_buffer) or preloaded_stderr
        current_output = output_file.read_text() if output_file.exists() else None
        if current_output is None or current_output == preexisting_output:
            output_content = _write_fallback_output(
                output_file,
                stdout_text=result_stdout,
                stderr_text=result_stderr,
                return_code=return_code,
            )
        else:
            output_content = current_output
        success = is_successful_output_content(output_content)
        update_success_output_backup(name, output_content)

        return success, result_stdout, result_stderr

    except subprocess.TimeoutExpired as e:
        timeout_msg = f"TIMEOUT after {timeout}s"
        # Capture any output produced before timeout
        timeout_output = ""
        if e.stdout:
            timeout_output = (
                e.stdout.decode() if isinstance(e.stdout, bytes) else e.stdout
            )
        timeout_err = ""
        if e.stderr:
            timeout_err = e.stderr.decode() if isinstance(e.stderr, bytes) else e.stderr
        timeout_content = f"=== TIMEOUT ===\n{timeout_msg}\n"
        if timeout_output:
            timeout_content += f"\n=== PARTIAL STDOUT ===\n{timeout_output}\n"
        if timeout_err:
            timeout_content += f"\n=== PARTIAL STDERR ===\n{timeout_err}\n"
        output_file.write_text(timeout_content)
        update_success_output_backup(name, timeout_content)
        return False, timeout_output, timeout_msg

    except Exception as e:
        error_msg = f"ERROR: {e}"
        error_content = f"=== ERROR ===\n{error_msg}\n"
        output_file.write_text(error_content)
        update_success_output_backup(name, error_content)
        return False, "", error_msg


def is_already_success(name: str) -> bool:
    """Check if the current .out result for a benchmark is successful."""
    content = read_existing_output(name)
    return content is not None and is_successful_output_content(content)


def is_already_timeout(name: str) -> bool:
    """Check if a benchmark already has a timed-out output file."""
    content = read_existing_output(name)
    if content is None:
        return False

    return is_timeout_output_content(content)


def resolve_benchmark_name(name: str) -> str:
    """Resolve a benchmark alias to a full benchmark path."""
    if name in BENCHMARKS:
        return name

    resolved = BENCHMARK_NAME_ALIASES.get(name, name)
    resolved_path = BASE_DIR / resolved
    if resolved_path.is_dir():
        nested_spec = resolved_path / resolved_path.name
        try:
            return str(nested_spec.relative_to(BASE_DIR))
        except ValueError:
            return str(nested_spec)
    return resolved


def has_required_files(name: str) -> bool:
    """Return True if both .tla and .config.json exist for a benchmark spec name."""
    spec = BASE_DIR / name
    if spec.is_dir():
        spec = spec / spec.name
    return (
        spec.with_suffix(".tla").exists() and spec.with_suffix(".config.json").exists()
    )


def validate_benchmarks(candidates: List[str]) -> List[str]:
    """Drop benchmarks with missing files and report what was skipped."""
    valid: List[str] = []
    seen: set[str] = set()
    for name in candidates:
        if name in seen:
            continue
        seen.add(name)
        if has_required_files(name):
            valid.append(name)
            continue
        print(f"Skipping invalid benchmark (missing .tla/.config.json): {name}")
    return valid


def prioritize_benchmarks(candidates: List[str]) -> List[str]:
    """Run historically shorter benchmarks first while keeping MongoLoglessDynamicRaft last."""
    indexed_candidates = [
        (
            index,
            name,
            BENCHMARK_ESTIMATED_SECONDS.get(name),
            get_failed_output_length(name),
        )
        for index, name in enumerate(candidates)
        if name != MONGODB_BENCHMARK
    ]
    indexed_candidates.sort(
        key=lambda item: (
            item[2] is None,
            item[2] if item[2] is not None else 0,
            item[3] is None,
            item[3] if item[3] is not None else 0,
            item[0],
        )
    )
    ordered = [name for _, name, _, _ in indexed_candidates]
    if MONGODB_BENCHMARK in candidates:
        ordered.append(MONGODB_BENCHMARK)
    return ordered


def shuffle_benchmarks(candidates: List[str], seed: int) -> List[str]:
    """Shuffle benchmarks reproducibly for one default batch invocation."""
    ordered = list(candidates)
    random.Random(seed).shuffle(ordered)
    return ordered


def configure_output_dir(path: str | Path) -> Path:
    """Set and return the output root for this benchmark invocation."""
    global OUTPUT_DIR

    OUTPUT_DIR = resolve_output_dir(path)
    return OUTPUT_DIR


def needs_openrouter_key() -> bool:
    """Check whether a live run is missing its OpenRouter credentials."""
    return (
        os.getenv("I3DP_LLM_PROVIDER", "").strip().lower() != "claude-code"
        and not os.getenv("OPENROUTER_API_KEY")
    )


def main():
    """Run all benchmarks and report results."""
    import argparse

    parser = argparse.ArgumentParser(description="Run I3DP benchmarks")
    parser.add_argument(
        "benchmarks",
        nargs="*",
        help="Specific benchmarks to run (default: baseline benchmarks only)",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=TIMEOUT_SECONDS,
        help="Optional timeout in seconds (default: 600).",
    )
    parser.add_argument(
        "--run_all",
        action="store_true",
        help="Run all benchmarks even if already successful",
    )
    parser.add_argument(
        "--output-dir",
        default="outputs",
        help="Output root for benchmark logs (default: outputs).",
    )
    parser.add_argument(
        "-j",
        "--parallel",
        type=int,
        default=1,
        metavar="N",
        help="Benchmark runs must be sequential; only 1 is allowed.",
    )
    parser.add_argument(
        "--run_timeout",
        action="store_true",
        help="Re-run benchmarks that previously timed out (skipped by default)",
    )
    parser.add_argument(
        "--live-output",
        action="store_true",
        help="Echo benchmark stdout/stderr to the terminal while still writing .out files.",
    )
    parser.add_argument(
        "--llm_model",
        type=str,
        default="anthropic/claude-opus-4.6",
        help="LLM model name (default: anthropic/claude-opus-4.6).",
    )
    llm_log_group = parser.add_mutually_exclusive_group()
    llm_log_group.add_argument(
        "--llm-record",
        metavar="PATH",
        help="Record LLM prompts and responses for one benchmark.",
    )
    llm_log_group.add_argument(
        "--llm-replay",
        metavar="PATH",
        help="Replay one benchmark from a recorded LLM log without API costs.",
    )
    parser.add_argument(
        "--tlc",
        action="store_true",
        help="Use TLC instead of Apalache for all benchmarks.",
    )
    args = parser.parse_args()
    configure_output_dir(args.output_dir)
    if args.parallel != 1:
        parser.error("TLC benchmark runs must be sequential; set --parallel to 1.")
    if args.llm_replay is None and needs_openrouter_key():
        parser.error(
            "OPENROUTER_API_KEY is not set; set it for live runs or use --llm-replay"
        )

    run_all = args.run_all
    requested = args.benchmarks if args.benchmarks else BENCHMARKS
    benchmarks_to_run = [resolve_benchmark_name(name) for name in requested]
    benchmarks_to_run = validate_benchmarks(benchmarks_to_run)
    timeout = args.timeout

    if not benchmarks_to_run:
        print("No valid benchmarks to run.")
        sys.exit(1)
    if (args.llm_record or args.llm_replay) and len(benchmarks_to_run) != 1:
        parser.error("--llm-record and --llm-replay require exactly one benchmark")

    # Filter out already successful and timed-out benchmarks unless overridden
    if not run_all and not args.benchmarks:
        filtered = [
            b
            for b in benchmarks_to_run
            if not is_already_success(b)
            and not (not args.run_timeout and is_already_timeout(b))
        ]
        skipped_success = sum(1 for b in benchmarks_to_run if is_already_success(b))
        skipped_timeout = sum(
            1
            for b in benchmarks_to_run
            if not is_already_success(b) and is_already_timeout(b)
        )
        benchmarks_to_run = filtered
        if skipped_success > 0:
            print(
                f"Skipping {skipped_success} already-successful benchmarks (use --run_all to override)"
            )
        if skipped_timeout > 0 and not args.run_timeout:
            print(
                f"Skipping {skipped_timeout} previously timed-out benchmarks (use --run_timeout to override)"
            )

    order_seed: Optional[int] = None
    if args.benchmarks:
        run_order_description = "user-provided benchmark order"
    else:
        order_seed = random.randint(1, 999999)
        benchmarks_to_run = shuffle_benchmarks(benchmarks_to_run, order_seed)
        run_order_description = f"randomized default order (seed {order_seed})"

    print("=" * 60)
    print("BENCHMARK RUNNER")
    print("=" * 60)
    if args.benchmarks:
        print(f"Benchmarks: {len(benchmarks_to_run)} selected")
    else:
        print(f"Benchmarks: {len(benchmarks_to_run)}/{len(BENCHMARKS)}")
    print(
        "Timeout per benchmark: "
        + ("none (run to completion)" if timeout is None else f"{timeout}s")
    )
    print(f"Parallel workers: {args.parallel}")
    print(f"Run order: {run_order_description}")
    print(f"Output directory: {OUTPUT_DIR}")

    results: List[tuple[str, str, str]] = []

    # Pre-generate seeds in the parent process to avoid forked workers
    # sharing the same random state and producing duplicate seeds.
    seeds = {name: random.randint(1, 999999) for name in benchmarks_to_run}

    current_benchmark: Optional[str] = None
    try:
        for name in benchmarks_to_run:
            current_benchmark = name
            success, stdout, stderr = run_benchmark(
                name,
                resolve_timeout(name, timeout),
                seeds[name],
                args.live_output,
                llm_model=args.llm_model,
                llm_record=args.llm_record,
                llm_replay=args.llm_replay,
                tlc=args.tlc,
            )
            output_content = get_output_file(name).read_text()
            outcome = classify_output_content(output_content)
            summary = (
                "" if outcome == "success" else summarize_output_content(output_content)
            )
            results.append((name, outcome, summary))

            if outcome == "success":
                status = "PASS"
            elif outcome == "timeout":
                status = "TIMEOUT"
            else:
                status = "ABNORMAL"
            print(f"\n[{status}] {name}")

            if outcome == "abnormal":
                print("\n" + "!" * 60)
                print("ABNORMAL RESULT DETECTED. Continuing benchmark run.")
                print(f"Benchmark: {name}")
                print(f"Summary: {summary}")
                print(f"Output file: {get_output_file(name).resolve()}")
                print(f"Debug command: {format_debug_command(name, seeds[name])}")
                print("!" * 60)
    except KeyboardInterrupt:
        print("\nInterrupted by user.")
        if current_benchmark is not None:
            print(f"Stopped while running: {current_benchmark}")
        print(f"Partial results saved to: {OUTPUT_DIR}/")
        sys.exit(130)

    # Summary
    print("\n" + "=" * 60)
    print("SUMMARY")
    print("=" * 60)

    passed = sum(1 for _, outcome, _ in results if outcome == "success")
    timed_out = sum(1 for _, outcome, _ in results if outcome == "timeout")
    abnormal = sum(1 for _, outcome, _ in results if outcome == "abnormal")
    failed = len(results) - passed

    print(f"Total: {len(results)}")
    print(f"Passed: {passed}")
    print(f"Timed out: {timed_out}")
    print(f"Abnormal: {abnormal}")
    print(f"Failed: {failed}")

    print("\nNon-passing benchmarks:")
    for name, outcome, summary in results:
        if outcome != "success":
            detail = f" ({summary})" if summary else ""
            print(f"  - {name} [{outcome.upper()}]{detail}")

    print(f"\nResults saved to: {OUTPUT_DIR}/")

    # Return non-zero if any failed
    sys.exit(0 if failed == 0 else 1)


if __name__ == "__main__":
    main()
