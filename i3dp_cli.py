#!/usr/bin/env python3
"""Entry point for I3DP."""

from __future__ import annotations

import io
import os
import sys
import threading
import traceback
from pathlib import Path
from typing import MutableMapping, Optional, Sequence

from run_benchmarks import (
    get_output_file,
    needs_openrouter_key,
    update_success_output_backup,
)

PROJECT_ROOT = Path(__file__).resolve().parent
SRC_DIR = PROJECT_ROOT / "src"
_MACOS_MALLOC_STACK_LOGGING_NOISE = (
    "MallocStackLogging: can't turn off malloc stack logging because it was not enabled."
)


def _strip_macos_malloc_stack_logging_env(env: MutableMapping[str, str]) -> None:
    """Remove macOS malloc stack logging toggles that leak into child processes."""
    for key in tuple(env):
        if key.startswith("MallocStackLogging"):
            env.pop(key, None)


_strip_macos_malloc_stack_logging_env(os.environ)


def _ensure_src_path() -> None:
    """Ensure local package imports resolve when the repo is not installed."""
    src_dir = str(SRC_DIR)
    if src_dir not in sys.path:
        sys.path.insert(0, src_dir)


def _normalize_exit_code(code: object) -> int:
    """Normalize a SystemExit code to an integer exit status."""
    if code is None:
        return 0
    if isinstance(code, int):
        return code
    if isinstance(code, str):
        print(code, file=sys.stderr)
        return 1
    return 1


def _extract_spec_arg(argv: Sequence[str]) -> Optional[str]:
    """Return the CLI --spec value when present."""
    idx = 0
    while idx < len(argv):
        token = argv[idx]
        if token == "--spec" and idx + 1 < len(argv):
            return argv[idx + 1]
        if token.startswith("--spec="):
            return token.split("=", 1)[1]
        idx += 1
    return None


def _has_option(argv: Sequence[str], option: str) -> bool:
    """Return whether an option is present in separate or --option=value form."""
    return any(token == option or token.startswith(f"{option}=") for token in argv)


def _resolve_output_file(argv: Sequence[str]) -> Optional[Path]:
    """Return the benchmark output file for the requested spec."""
    spec = _extract_spec_arg(argv)
    if not spec:
        return None
    return get_output_file(spec)


class _SectionedTee(io.TextIOBase):
    """Mirror writes to the console and the benchmark .out file."""

    def __init__(
        self,
        console_handle: io.TextIOBase,
        output_handle: io.TextIOBase,
        section_header: str,
        lock: threading.Lock,
    ) -> None:
        self._console_handle = console_handle
        self._output_handle = output_handle
        self._section_header = section_header
        self._lock = lock
        self._header_written = False

    @property
    def encoding(self) -> str:
        return getattr(self._console_handle, "encoding", "utf-8")

    def writable(self) -> bool:
        return True

    def isatty(self) -> bool:
        return bool(getattr(self._console_handle, "isatty", lambda: False)())

    def fileno(self) -> int:
        return self._console_handle.fileno()

    def flush(self) -> None:
        with self._lock:
            self._output_handle.flush()
        self._console_handle.flush()

    def write(self, text: str) -> int:
        if not text:
            return 0
        with self._lock:
            if not self._header_written:
                self._output_handle.write(self._section_header)
                self._header_written = True
            self._output_handle.write(text)
            self._output_handle.flush()
        self._console_handle.write(text)
        self._console_handle.flush()
        return len(text)


def _write_return_code(
    output_handle: io.TextIOBase,
    console_handle: io.TextIOBase,
    lock: threading.Lock,
    exit_code: int,
) -> None:
    """Append the final return-code marker to both console and .out."""
    trailer = f"\n=== RETURN CODE: {exit_code} ===\n"
    with lock:
        output_handle.write(trailer)
        output_handle.flush()
    console_handle.write(trailer)
    console_handle.flush()


def _run_cli_main() -> int:
    """Import and run the package CLI, returning its exit status."""
    _ensure_src_path()
    try:
        from i3dp.cli import main as package_main
    except ImportError:
        print("Error: Could not import i3dp package.", file=sys.stderr)
        return 1

    try:
        package_main()
    except SystemExit as exc:
        return _normalize_exit_code(exc.code)
    return 0


def _run_with_output_capture(argv: Sequence[str]) -> int:
    """Run the package CLI while mirroring terminal output into outputs/."""
    output_file = _resolve_output_file(argv)
    if output_file is None:
        return _run_cli_main()

    output_file.parent.mkdir(parents=True, exist_ok=True)
    output_lock = threading.Lock()
    original_stdout = sys.stdout
    original_stderr = sys.stderr

    with output_file.open("w", encoding="utf-8", buffering=1) as output_handle:
        stdout_tee = _SectionedTee(
            original_stdout,
            output_handle,
            "=== STDOUT ===\n",
            output_lock,
        )
        stderr_tee = _SectionedTee(
            original_stderr,
            output_handle,
            "=== STDERR ===\n",
            output_lock,
        )
        sys.stdout = stdout_tee
        sys.stderr = stderr_tee
        exit_code = 1
        try:
            print(f"Output: {output_file}")
            exit_code = _run_cli_main()
        except BaseException:
            traceback.print_exc()
            exit_code = 1
        finally:
            _write_return_code(output_handle, original_stdout, output_lock, exit_code)
            sys.stdout = original_stdout
            sys.stderr = original_stderr
            stdout_tee.close()
            stderr_tee.close()

    update_success_output_backup(_extract_spec_arg(argv), output_file.read_text())
    return exit_code


def main(argv: Optional[Sequence[str]] = None) -> int:
    """Run the CLI wrapper and return an exit status."""
    resolved_argv = list(sys.argv[1:] if argv is None else argv)
    if not _has_option(resolved_argv, "--llm-replay") and needs_openrouter_key():
        print(
            "ERROR: OPENROUTER_API_KEY is not set.\n"
            "Obtain an API key from https://openrouter.ai/keys and run:\n"
            "  export OPENROUTER_API_KEY='sk-or-v1-...'\n"
            "Or add it to your shell profile (~/.zshrc, ~/.bashrc, etc.)."
        )
        return 1
    return _run_with_output_capture(resolved_argv)


if __name__ == "__main__":
    sys.exit(main())
