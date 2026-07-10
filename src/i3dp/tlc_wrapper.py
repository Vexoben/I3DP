import random
import tempfile
import logging
import subprocess
import os
import sys
import re
import shlex
from pathlib import Path
from dataclasses import dataclass
from typing import Dict, List, Literal, Optional, Set, Tuple

from .utils import greplines
from .config import get_config

TLC_MAX_SET_SIZE = 10**8
TLC_OPTION_CHECK_ALL_INVARIANTS = "-checkAllInvariants"
TLC_OPTION_NO_GENERATE_SPEC_TE = "-noGenerateSpecTE"
TLC_DFID_FALLBACK_DEPTH = int(os.environ.get("TLC_DFID_FALLBACK_DEPTH", "1000000"))
_TLC_TRACE_LOGGING_ENABLED = False
_TLC_OUTPUT_CAPTURE_PATH: Optional[Path] = None
_TLC_OUTPUT_CAPTURE_HAS_WRITTEN = False
_TLC_DFID_RETRY_MARKERS = (
    "java.rmi.server.ExportException: Listen failed on port: 0",
    "java.net.SocketException: Operation not permitted",
)

# TLC error patterns that indicate a fatal failure (not a normal invariant violation).
_TLC_FATAL_PATTERNS = [
    r"Error: TLC threw an unexpected exception",
    r"Error: The specification .* could not be found",
    r"Error: [Pp]arsing",
    r"Error: The configuration file .* could not be found",
    r"Error: TLC ran out of memory",
    r"Error: Java ran out of memory",
    r"java\.lang\.OutOfMemoryError",
    r"tlc2\.tool\.ConfigFileException",
    r"Error: The spec .* is malformed",
]


class TLCError(Exception):
    """Raised when TLC encounters a fatal error during execution."""

    def __init__(self, message: str, tlc_output: Optional[List[str]] = None):
        super().__init__(message)
        self.tlc_output = tlc_output or []


def combine_tlc_output(
    stdout_lines: List[str], stderr_lines: Optional[List[str]] = None
) -> List[str]:
    """Return TLC stdout/stderr as a single labeled transcript."""
    combined: List[str] = []
    if stdout_lines:
        combined.append("=== TLC stdout ===")
        combined.extend(stdout_lines)
    if stderr_lines:
        combined.append("=== TLC stderr ===")
        combined.extend(stderr_lines)
    return combined


def get_tlc_max_set_size() -> int:
    """Return the TLC max-set-size override for the current process environment."""
    return int(os.environ.get("TLC_MAX_SET_SIZE", str(TLC_MAX_SET_SIZE)))


def set_tlc_trace_logging(enabled: bool) -> None:
    """Enable or disable verbose TLC command/stdout/stderr logging."""
    global _TLC_TRACE_LOGGING_ENABLED
    _TLC_TRACE_LOGGING_ENABLED = enabled


def set_tlc_output_capture_path(path: Optional[str | Path]) -> None:
    """Enable or disable TLC transcript capture to a file."""
    global _TLC_OUTPUT_CAPTURE_PATH, _TLC_OUTPUT_CAPTURE_HAS_WRITTEN
    if path is None:
        _TLC_OUTPUT_CAPTURE_PATH = None
        _TLC_OUTPUT_CAPTURE_HAS_WRITTEN = False
        return
    _TLC_OUTPUT_CAPTURE_PATH = Path(path).resolve()
    _TLC_OUTPUT_CAPTURE_HAS_WRITTEN = False


def get_tlc_output_capture_path() -> Optional[Path]:
    """Return the current TLC transcript capture path, if configured."""
    return _TLC_OUTPUT_CAPTURE_PATH


def _append_tlc_output_capture(text: str) -> None:
    """Append TLC transcript text when capture is enabled."""
    global _TLC_OUTPUT_CAPTURE_HAS_WRITTEN
    if _TLC_OUTPUT_CAPTURE_PATH is None or not text:
        return
    _TLC_OUTPUT_CAPTURE_PATH.parent.mkdir(parents=True, exist_ok=True)
    with _TLC_OUTPUT_CAPTURE_PATH.open("a", encoding="utf-8") as handle:
        handle.write(text)
    _TLC_OUTPUT_CAPTURE_HAS_WRITTEN = True


def format_tlc_command(cmd: List[str]) -> str:
    """Return a shell-escaped TLC command string."""
    return shlex.join(str(part) for part in cmd)


def log_tlc_command(
    cmd: List[str], *, cwd: Optional[str] = None, context: str = "run"
) -> None:
    """Emit a reproducible TLC command when trace logging is enabled."""
    rendered = format_tlc_command(cmd)
    location = f" cwd={cwd}" if cwd else ""
    _append_tlc_output_capture(
        f"=== TLC command [{context}]{location} ===\n{rendered}\n\n"
    )
    if not _TLC_TRACE_LOGGING_ENABLED:
        return
    if cwd:
        logging.info("TLC command (%s, cwd=%s): %s", context, cwd, rendered)
        return
    logging.info("TLC command (%s): %s", context, rendered)


def log_tlc_output_lines(
    *,
    stdout_lines: Optional[List[str]] = None,
    stderr_lines: Optional[List[str]] = None,
    context: str = "run",
) -> None:
    """Emit TLC stdout/stderr lines when trace logging is enabled."""
    capture_lines = []
    for line in stdout_lines or []:
        capture_lines.append(f"[stdout][{context}] {line}\n")
    for line in stderr_lines or []:
        capture_lines.append(f"[stderr][{context}] {line}\n")
    if capture_lines:
        _append_tlc_output_capture("".join(capture_lines))
    if not _TLC_TRACE_LOGGING_ENABLED:
        return
    for line in stdout_lines or []:
        logging.info("[TLC stdout][%s] %s", context, line)
    for line in stderr_lines or []:
        logging.info("[TLC stderr][%s] %s", context, line)


def _record_tlc_stderr(stderr_lines: List[str], *, context: str = "run") -> None:
    """Record TLC stderr lines to the transcript and logger."""
    if not stderr_lines:
        return
    log_tlc_output_lines(stderr_lines=stderr_lines, context=context)
    if _TLC_TRACE_LOGGING_ENABLED:
        return
    for stderr_line in stderr_lines:
        logging.warning("[TLC stderr] %s", stderr_line)


def should_retry_with_dfid(
    stdout_lines: Optional[List[str]] = None,
    stderr_lines: Optional[List[str]] = None,
) -> bool:
    """Return True when TLC hit the sandboxed Java/RMI failure seen on BFS runs."""
    combined = "\n".join((stdout_lines or []) + (stderr_lines or []))
    return all(marker in combined for marker in _TLC_DFID_RETRY_MARKERS)


def append_dfid_flag(cmd: List[str], depth: int = TLC_DFID_FALLBACK_DEPTH) -> List[str]:
    """Return a TLC command with a DFID flag inserted ahead of TLC options."""
    if "-dfid" in cmd:
        return list(cmd)
    out = list(cmd)
    try:
        tlc_idx = out.index("tlc2.TLC")
    except ValueError:
        out.extend(["-dfid", str(depth)])
        return out
    out[tlc_idx + 1 : tlc_idx + 1] = ["-dfid", str(depth)]
    return out


TLCOutcomeMode = Literal["invariant_check", "cti_generation"]


@dataclass(frozen=True)
class TLCOutcome:
    """Structured classification of a TLC run result."""

    mode: TLCOutcomeMode
    exit_code: Optional[int]
    has_completion_marker: bool
    has_invariant_violation: bool
    has_deadlock: bool
    has_assumption_false: bool
    has_assert_failure: bool
    fatal_output_line: Optional[str]
    fatal_stderr_line: Optional[str]
    accepted: bool
    reason: Optional[str]


def _check_for_fatal_errors(lines: List[str]) -> Optional[str]:
    """Scan TLC output lines for fatal error patterns.

    Returns the first matching error line, or None if no fatal error found.
    """
    for line in lines:
        for pattern in _TLC_FATAL_PATTERNS:
            if re.search(pattern, line):
                return line
    return None


def _has_completion_marker(lines: List[str]) -> bool:
    return any(
        re.search(r"Model checking completed", l) or re.search(r"Finished in", l)
        for l in lines
    )


def _has_invariant_violation(lines: List[str]) -> bool:
    return any(
        re.search(r"Error: Invariant .* is violated(?:\.| by the initial state:)", line)
        for line in lines
    )


def _has_invariant_equal_false(lines: List[str]) -> bool:
    return any(
        re.search(r"Error: The invariant of .* is equal to FALSE", line)
        for line in lines
    )


def _has_deadlock_violation(lines: List[str]) -> bool:
    return any("Error: Deadlock reached." in line for line in lines)


def _has_assumption_false(lines: List[str]) -> bool:
    return any(re.search(r"Error: Assumption .* is false\.", line) for line in lines)


def _has_assert_failure(lines: List[str]) -> bool:
    return any(
        "The first argument of Assert evaluated to FALSE" in line for line in lines
    )


def classify_tlc_outcome(
    exit_code: Optional[int],
    tlc_lines: List[str],
    stderr_lines: Optional[List[str]] = None,
    *,
    mode: TLCOutcomeMode = "invariant_check",
    parsed_cti_count: int = 0,
    require_completion: bool = False,
) -> TLCOutcome:
    """Classify TLC process outcome using mode-aware rules.

    Args:
        exit_code: TLC process return code.
        tlc_lines: TLC stdout lines.
        stderr_lines: TLC stderr lines.
        mode: Outcome policy mode.
        parsed_cti_count: Number of parsed CTIs (used for CTI mode).
        require_completion: If True, require a TLC completion marker.
    """
    stderr_lines = stderr_lines or []
    has_completion_marker = _has_completion_marker(tlc_lines)
    has_invariant_violation = _has_invariant_violation(tlc_lines)
    has_invariant_equal_false = _has_invariant_equal_false(tlc_lines)
    has_deadlock = _has_deadlock_violation(tlc_lines)
    has_assumption_false = _has_assumption_false(tlc_lines)
    has_assert_failure = _has_assert_failure(tlc_lines)
    fatal_output_line = _check_for_fatal_errors(tlc_lines)
    fatal_stderr_line = _check_for_fatal_errors(stderr_lines)

    def rejected(reason: str) -> TLCOutcome:
        return TLCOutcome(
            mode=mode,
            exit_code=exit_code,
            has_completion_marker=has_completion_marker,
            has_invariant_violation=has_invariant_violation,
            has_deadlock=has_deadlock,
            has_assumption_false=has_assumption_false,
            has_assert_failure=has_assert_failure,
            fatal_output_line=fatal_output_line,
            fatal_stderr_line=fatal_stderr_line,
            accepted=False,
            reason=reason,
        )

    def accepted() -> TLCOutcome:
        return TLCOutcome(
            mode=mode,
            exit_code=exit_code,
            has_completion_marker=has_completion_marker,
            has_invariant_violation=has_invariant_violation,
            has_deadlock=has_deadlock,
            has_assumption_false=has_assumption_false,
            has_assert_failure=has_assert_failure,
            fatal_output_line=fatal_output_line,
            fatal_stderr_line=fatal_stderr_line,
            accepted=True,
            reason=None,
        )

    if fatal_output_line:
        return rejected(f"TLC fatal error: {fatal_output_line}")
    if fatal_stderr_line:
        return rejected(f"TLC fatal error (stderr): {fatal_stderr_line}")
    if exit_code is None:
        return rejected("TLC did not report an exit code")

    if mode in ("invariant_check", "cti_generation"):
        if has_assumption_false:
            return rejected("TLC assumption evaluated to false")
        if has_deadlock:
            return rejected("TLC reported deadlock")
        if has_assert_failure:
            return rejected("TLC Assert evaluated to FALSE")

    if mode == "cti_generation":
        if exit_code == 0:
            if has_invariant_violation and parsed_cti_count <= 0:
                return rejected(
                    "CTI generation exit 0 with invariant-violation marker without parsed CTIs"
                )
            if require_completion and not has_completion_marker:
                return rejected("CTI generation missing completion marker")
            return accepted()
        # Accept common TLC exit codes: 12 (invariant violation), 13 (deadlock),
        # 75 (assertion failure), 150 (simulation mode), 255 (various TLC errors)
        if exit_code in (12, 13, 75, 150, 255):
            # Exit codes 12 and 255 indicate potential invariant violations
            if exit_code in (12, 255):
                # If TLC reports invariant violation, we MUST have parsed CTIs
                if has_invariant_violation and parsed_cti_count <= 0:
                    return rejected(
                        f"CTI generation exit {exit_code} with invariant-violation marker without parsed CTIs"
                    )
                # If we have CTIs, require invariant violation marker
                if parsed_cti_count > 0 and not has_invariant_violation:
                    return rejected(
                        f"CTI generation exit {exit_code} with CTIs without invariant-violation evidence"
                    )
            # Accept: either no violation (already inductive), or violation with valid CTIs
            return accepted()
        return rejected(f"Unexpected CTI generation exit code {exit_code}")

    if mode == "invariant_check":
        if exit_code == 0:
            if require_completion and not has_completion_marker:
                return rejected("Invariant check missing completion marker")
            return accepted()
        if (
            (exit_code == 12 and has_invariant_violation)
            or has_invariant_equal_false
        ):
            if require_completion and not has_completion_marker:
                return rejected("Invariant check missing completion marker")
            return accepted()
        return rejected(f"Unexpected invariant-check exit code {exit_code}")

    return rejected(f"Unexpected {mode} exit code {exit_code}")


def build_tlc_command(
    java: str,
    tla2tools_jar,
    tmpdir: str,
    metadir_path,
    tlc_workers: int | str,
    tlc_flags: str,
    conf,  # Config object for TLC option support flags
    config,  # TLC config file name
    spec,
    check_all_invariants: bool,
    continue_on_violation: bool,
    extra_jvm_args: Optional[List[str]] = None,
    extra_tlc_args: Optional[List[str]] = None,
    max_set_size: Optional[int] = None,
    add_deadlock: bool = True,
    force_dfid: bool = False,
) -> list:
    cmd = [
        java,
        "-Xmx4g",
        "-XX:+UseParallelGC",
    ]
    cmd.extend(extra_jvm_args or [])
    cmd.extend(
        [
            f"-Djava.io.tmpdir={tmpdir}",
            "-cp",
            str(tla2tools_jar),
            "tlc2.TLC",
        ]
    )
    if force_dfid:
        cmd.extend(["-dfid", str(TLC_DFID_FALLBACK_DEPTH)])
    if tlc_flags:
        cmd.extend(tlc_flags.split())
    cmd.extend(extra_tlc_args or [])
    cmd.extend(
        [
            "-maxSetSize",
            str(get_tlc_max_set_size() if max_set_size is None else max_set_size),
            "-metadir",
            str(metadir_path),
        ]
    )
    if conf.tlc_supports_no_generate_spec_te:
        cmd.append(TLC_OPTION_NO_GENERATE_SPEC_TE)
    if check_all_invariants:
        if conf.tlc_supports_check_all_invariants:
            cmd.append(TLC_OPTION_CHECK_ALL_INVARIANTS)
        else:
            logging.info(
                "TLC option %s is not supported by %s; fallback to -continue mode only.",
                TLC_OPTION_CHECK_ALL_INVARIANTS,
                tla2tools_jar,
            )
    if add_deadlock:
        cmd.append("-deadlock")
    if continue_on_violation:
        cmd.append("-continue")
    cmd.extend(
        [
            "-workers",
            str(tlc_workers),
        ]
    )
    if config:
        cmd.extend(["-config", config])
    cmd.append(spec)
    return cmd


def _build_tlc_command(
    java: str,
    tla2tools_jar,
    tmpdir: str,
    metadir_path,
    tlc_workers: int | str,
    tlc_flags: str,
    conf,
    config,
    spec,
    check_all_invariants: bool,
    continue_on_violation: bool,
    force_dfid: bool = False,
) -> list:
    return build_tlc_command(
        java,
        tla2tools_jar,
        tmpdir,
        metadir_path,
        tlc_workers,
        tlc_flags,
        conf,
        config,
        spec,
        check_all_invariants,
        continue_on_violation,
        force_dfid=force_dfid,
    )


def _read_tlc_output(subproc, *, context: str = "run") -> tuple:
    """Read TLC stdout line by line. Returns (lines, stderr_bytes)."""
    tlc_lines = []
    line_str = ""
    stdout_encoding = sys.stdout.encoding or "utf-8"
    try:
        while True:
            new_stdout = subproc.stdout.read(1).decode(stdout_encoding)
            if new_stdout == "":
                break
            if new_stdout == os.linesep:
                log_tlc_output_lines(stdout_lines=[line_str], context=context)
                tlc_lines.append(line_str)
                line_str = ""
            else:
                line_str += new_stdout
        if line_str:
            log_tlc_output_lines(stdout_lines=[line_str], context=context)
            tlc_lines.append(line_str)
    finally:
        stderr_bytes = subproc.stderr.read()
        subproc.stdout.close()
        subproc.stderr.close()
        subproc.wait()
    return tlc_lines, stderr_bytes


def _run_tlc_subprocess_with_dfid_fallback(
    cmd: List[str],
    cwd: Optional[str],
    context: str,
) -> Tuple[List[str], bytes, int]:
    """Run TLC subprocess with automatic DFID fallback on sandbox failures.

    Returns:
        Tuple of (stdout_lines, stderr_bytes, exit_code)
    """
    log_tlc_command(cmd, cwd=cwd, context=context)
    subproc = subprocess.Popen(
        cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=cwd
    )
    tlc_lines, stderr_bytes = _read_tlc_output(subproc, context=context)
    exit_code = subproc.returncode

    stderr_text = stderr_bytes.decode(sys.stderr.encoding or "utf-8", errors="replace")
    stderr_lines = stderr_text.splitlines()

    if should_retry_with_dfid(tlc_lines, stderr_lines):
        _record_tlc_stderr(stderr_lines, context=context)
        retry_cmd = append_dfid_flag(cmd)

        # Update metadir to avoid collision
        if "-metadir" in retry_cmd:
            metadir_idx = retry_cmd.index("-metadir") + 1
            original_metadir = Path(retry_cmd[metadir_idx])
            retry_metadir = (
                original_metadir.parent
                / f"{original_metadir.name}_dfid_{random.randint(0,1000000)}"
            )
            retry_cmd[metadir_idx] = str(retry_metadir)

        logging.warning(
            "TLC run hit Java sandbox port-binding failure; retrying with DFID depth %d.",
            TLC_DFID_FALLBACK_DEPTH,
        )
        log_tlc_command(retry_cmd, cwd=cwd, context=f"{context} dfid fallback")
        retry_proc = subprocess.Popen(
            retry_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=cwd
        )
        tlc_lines, stderr_bytes = _read_tlc_output(
            retry_proc, context=f"{context} dfid fallback"
        )
        exit_code = retry_proc.returncode

    return tlc_lines, stderr_bytes, exit_code


def _validate_tlc_exit(
    exit_code: int,
    stderr_bytes: bytes,
    tlc_lines: list,
    *,
    context: str = "run",
    mode: TLCOutcomeMode = "invariant_check",
    parsed_cti_count: int = 0,
    require_completion: bool = False,
) -> TLCOutcome:
    if stderr_bytes:
        stderr_text = stderr_bytes.decode(
            sys.stderr.encoding or "utf-8", errors="replace"
        )
        stderr_lines = stderr_text.splitlines()
        _record_tlc_stderr(stderr_lines, context=context)
    else:
        stderr_lines = []

    outcome = classify_tlc_outcome(
        exit_code,
        tlc_lines,
        stderr_lines,
        mode=mode,
        parsed_cti_count=parsed_cti_count,
        require_completion=require_completion,
    )
    logging.debug(
        "TLC outcome mode=%s exit=%s accepted=%s completion=%s inv=%s deadlock=%s assumption=%s assert=%s",
        outcome.mode,
        outcome.exit_code,
        outcome.accepted,
        outcome.has_completion_marker,
        outcome.has_invariant_violation,
        outcome.has_deadlock,
        outcome.has_assumption_false,
        outcome.has_assert_failure,
    )
    if not outcome.accepted:
        raise TLCError(
            outcome.reason or "TLC run rejected by outcome policy",
            tlc_output=combine_tlc_output(tlc_lines, stderr_lines),
        )
    return outcome


def runtlc(
    spec,
    config=None,
    tlc_workers=6,
    cwd=None,
    java="java",
    tlc_flags="",
    check_all_invariants=True,
    continue_on_violation=True,
    outcome_mode: TLCOutcomeMode = "invariant_check",
    require_completion: bool = False,
):
    # Make a best effort to attempt to avoid collisions between different
    # instances of TLC running on the same machine.
    base_dir = None
    if cwd:
        base_dir = str(Path(cwd).resolve())
    else:
        for candidate in (config, spec):
            if not candidate:
                continue
            candidate_path = Path(candidate)
            if candidate_path.parent != Path("."):
                base_dir = str((Path.cwd() / candidate_path).resolve().parent)
                break
    conf = get_config(base_dir)
    metadir_path = conf.get_states_dir(f"states_{random.randint(0,1000000000)}")
    with tempfile.TemporaryDirectory() as dirpath:
        cmd = _build_tlc_command(
            java,
            conf.tla2tools_jar_path,
            dirpath,
            metadir_path,
            tlc_workers,
            tlc_flags,
            conf,  # Config object
            config,  # TLC config file
            spec,
            check_all_invariants,
            continue_on_violation,
        )
        tlc_lines, stderr_bytes, exit_code = _run_tlc_subprocess_with_dfid_fallback(
            cmd, cwd, "runtlc"
        )
    _validate_tlc_exit(
        exit_code,
        stderr_bytes,
        tlc_lines,
        context="runtlc",
        mode=outcome_mode,
        require_completion=require_completion,
    )
    return tlc_lines


def runtlc_check_violated_invariants(
    spec,
    config=None,
    tlc_workers=6,
    cwd=None,
    java="java",
    check_all_invariants=True,
    continue_on_violation=True,
    require_completion=True,
) -> Set[str]:
    lines = runtlc(
        spec,
        config=config,
        tlc_workers=tlc_workers,
        cwd=cwd,
        java=java,
        check_all_invariants=check_all_invariants,
        continue_on_violation=continue_on_violation,
        outcome_mode="invariant_check",
        require_completion=False,
    )
    invs_violated: Set[str] = set()
    for l in greplines("is violated", lines):
        res = re.match(
            r".*Invariant ([A-Za-z_][A-Za-z0-9_]*) is violated(?:\.| by the initial state:)",
            l,
        )
        if res:
            invname = res.group(1)
            invs_violated.add(invname)
    for l in greplines("is equal to FALSE", lines):
        res = re.match(
            r".*The invariant of ([A-Za-z_][A-Za-z0-9_]*) is equal to FALSE",
            l,
        )
        if res:
            invname = res.group(1)
            invs_violated.add(invname)
    has_completion = _has_completion_marker(lines)
    if not has_completion:
        if invs_violated and not require_completion:
            return invs_violated
        raise TLCError(
            "TLC invariant check output missing 'Model checking completed' marker; "
            "TLC may have crashed mid-run.",
            tlc_output=lines,
        )
    return invs_violated
