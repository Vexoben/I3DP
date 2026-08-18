"""Command-line interface for I3DP."""

import argparse
import collections
import json
import logging
import os
import platform
import random
import shlex
import subprocess
import sys
from dataclasses import dataclass, replace
from datetime import datetime
from pathlib import Path
from typing import Any, Optional, Sequence

from . import cleanup
from .config import get_config
from .core import InductiveInvGen
from .llm_interface import (
    LLMExecutionLogError,
    configure_llm_execution_log,
    finish_llm_execution_log,
    read_llm_execution_log_metadata,
)
from .tlc_wrapper import (
    TLCError,
    get_tlc_output_capture_path,
    set_tlc_output_capture_path,
    set_tlc_trace_logging,
)

PROJECT_ROOT = Path(__file__).resolve().parents[2]
ALL_TLC_UNSUPPORTED_SPECS = frozenset(
    {"learning_switch", "learning_switch_i4", "paxos_epr"}
)


@dataclass(frozen=True)
class SpecInputs:
    spec_path: Path
    specname: str
    specdir: str
    spec_config: dict[str, Any]


@dataclass(frozen=True)
class RunSettings:
    seed: int
    requested_seed: Optional[int]
    tlc_workers: int | str
    llm_model_name: Optional[str]
    status_ui: str
    use_apalache: bool
    force_tlc: bool
    requested_apalache_heap_gb: Optional[int]
    apalache_heap_gb: Optional[int]
    apalache_heap_source: str
    detected_total_ram_gb: Optional[int]

    @classmethod
    def from_args(cls, args: argparse.Namespace) -> "RunSettings":
        resolved_seed = args.seed if args.seed is not None else random.randint(1, 999999)
        requested_apalache_heap_gb = getattr(args, "apalache_heap_gb", None)
        force_tlc = getattr(args, "all_tlc", False)
        return cls(
            seed=resolved_seed,
            requested_seed=args.seed,
            tlc_workers=args.tlc_workers,
            llm_model_name=args.llm_model,
            status_ui=getattr(args, "status_ui", "auto"),
            use_apalache=not force_tlc,
            force_tlc=force_tlc,
            requested_apalache_heap_gb=requested_apalache_heap_gb,
            apalache_heap_gb=requested_apalache_heap_gb,
            apalache_heap_source="cli" if requested_apalache_heap_gb is not None else "unset",
            detected_total_ram_gb=None,
        )


def _save_results(invgen: InductiveInvGen, results_dirname: str) -> None:
    """Save invariant generation results to disk.

    Args:
        invgen: The InductiveInvGen instance with results.
        results_dirname: Directory name for results.
    """
    specdir = invgen.specdir
    specname = invgen.specname

    conf = get_config(specdir)
    results_dir = Path(results_dirname) / specname
    results_dir.mkdir(parents=True, exist_ok=True)

    ind_spec_name = f"{specname}_IndAutoGen_{invgen.seed}.tla"
    spec_filepath = results_dir / ind_spec_name

    with open(spec_filepath, "w") as f:
        f.write(f"---- MODULE {ind_spec_name.replace('.tla', '')} ----\n")
        f.write(f"EXTENDS {specname}\n\n")
        f.write("\\* i3dp.py stats\n")
        f.write("\\* -----------------\n")
        stats = invgen.get_stats_obj()
        for stat in stats:
            f.write(f"\\* {stat}: {stats[stat]}\n")
        f.write("\n")
        f.write("\\* Inductive strengthening conjuncts\n")
        for c in invgen.strengthening_conjuncts:
            f.write(f"{c[0]}_def == {c[1]}\n")
        f.write("\n")
        f.write("\\* The inductive invariant candidate.\n")
        f.write(f"IndAuto ==\n")
        f.write(f"  /\\ {invgen.typeok}\n")
        f.write(f"  /\\ {invgen.safety}\n")
        conj_def_names = [c[0] + "_def" for c in invgen.strengthening_conjuncts]
        for c in conj_def_names:
            f.write(f"  /\\ {c}\n")
        f.write("\n")
        alldefs = ",".join(
            ([invgen.typeok, "Init", "Next", "IndAuto", invgen.safety] + conj_def_names)
        )
        proof_lines = [
            "\\* TLAPS Proof skeleton.\n" "\\* THEOREM Init => IndAuto \n",
            "\\*  BY DEF " + alldefs + "\n",
            "\\* THEOREM IndAuto /\\ Next => IndAuto'\n"
            "\\*  BY DEF " + alldefs + "\n",
        ]
        f.writelines(proof_lines)
        f.write(f"====\n")

    results_obj = invgen.get_stats_obj()
    results_fname = results_dir / f"{specname}_seed-{invgen.seed}.results.json"

    with open(results_fname, "w") as f:
        json.dump(results_obj, f, indent=4)

    logging.info(f"Results saved to {results_dir}")


def _parse_tlc_workers_arg(value: str) -> int | str:
    """Parse a TLC worker-count CLI argument."""
    normalized = value.strip().lower()
    if normalized == "auto":
        return "auto"
    return int(value)


def _parse_positive_int_arg(value: str) -> int:
    """Parse a strictly positive integer CLI argument."""
    parsed = int(value)
    if parsed <= 0:
        raise argparse.ArgumentTypeError("value must be a positive integer")
    return parsed


def parse_args(argv: Optional[Sequence[str]] = None):
    """Parse command-line arguments."""
    parser = argparse.ArgumentParser(
        description="I3DP: Inductive Invariant Inference for TLA+"
    )
    parser.add_argument(
        "--spec",
        required=True,
        help="Name of protocol benchmark to run (given as 'benchmarks/<spec_name>').",
    )
    parser.add_argument(
        "--seed",
        type=int,
        default=None,
        help="Seed for RNG. Defaults to a random value when omitted.",
    )
    parser.add_argument(
        "--tlc_workers",
        type=_parse_tlc_workers_arg,
        default="auto",
        help="Number of TLC worker threads to use, or 'auto' to let TLC choose.",
    )
    parser.add_argument("--java_exe", default=None, help="Path to Java binary.")
    parser.add_argument(
        "--debug", action="store_true", help="Output debug info to log."
    )
    parser.add_argument(
        "--trace-tlc",
        action="store_true",
        help="Echo raw TLC commands and stdout/stderr to the terminal for debugging.",
    )
    parser.add_argument(
        "--status-ui",
        choices=("auto", "on", "off"),
        default="auto",
        help="Control the live status box: auto-detect, force on, or disable it.",
    )
    parser.add_argument("--log_file", help="Log output file.")
    parser.add_argument(
        "--save_result",
        action="store_true",
        help="Whether to save result statistics to a file",
    )
    parser.add_argument(
        "--results_dir",
        default="results",
        help="Directory to save results.",
    )
    parser.add_argument(
        "--llm_model",
        default=None,
        help="LLM model name. Defaults to auto-select by provider priority.",
    )
    llm_log_group = parser.add_mutually_exclusive_group()
    llm_log_group.add_argument(
        "--llm-record",
        metavar="PATH",
        help="Record each LLM prompt and response to a new replayable JSONL log.",
    )
    llm_log_group.add_argument(
        "--llm-replay",
        metavar="PATH",
        help="Replay LLM responses from a recorded JSONL log without API access.",
    )
    parser.add_argument(
        "--no-cleanup",
        action="store_true",
        help="Disable automatic cleanup of temporary files.",
    )
    parser.add_argument(
        "--cleanup-only",
        action="store_true",
        help="Clean temporary files without running analysis.",
    )
    parser.add_argument(
        "--tlc-pool-size",
        type=int,
        default=4,
        help="Maximum number of concurrent TLC processes in the IC3 query process pool.",
    )
    parser.add_argument(
        "--no-parallel-queries",
        action="store_true",
        help="Disable parallel IC3 queries; use sequential execution instead.",
    )
    checker_group = parser.add_mutually_exclusive_group()
    checker_group.add_argument(
        "--use_apalache",
        action="store_true",
        help=(
            "Use Apalache for supported checks. This compatibility flag is optional "
            "because Apalache is enabled by default."
        ),
    )
    checker_group.add_argument(
        "--tlc",
        "--all_tlc",
        dest="all_tlc",
        action="store_true",
        help="Disable Apalache and keep all checks on TLC.",
    )
    parser.add_argument(
        "--apalache-heap-gb",
        type=_parse_positive_int_arg,
        default=None,
        help=(
            "Maximum Apalache JVM heap in GB. Defaults to an auto-selected value capped "
            "at 12GB and reduced on lower-memory machines."
        ),
    )
    args = parser.parse_args(argv)
    if args.all_tlc and args.apalache_heap_gb is not None:
        parser.error("--apalache-heap-gb cannot be used with --all_tlc")
    return args


def _setup_logging(args) -> None:
    handlers: list[logging.Handler] = [logging.StreamHandler(sys.stdout)]
    if args.log_file:
        handlers.append(logging.FileHandler(args.log_file))
    log_level = logging.DEBUG if args.debug else logging.INFO
    logging.basicConfig(
        level=log_level,
        format="%(asctime)s [%(levelname)s] %(message)s",
        handlers=handlers,
    )
    set_tlc_trace_logging(args.trace_tlc)
    logging.info("I3DP started with arguments: %s", args)


def _apply_llm_replay_seed(args: argparse.Namespace) -> None:
    """Use and validate the deterministic seed stored in a replay log."""
    if not args.llm_replay:
        return
    metadata = read_llm_execution_log_metadata(args.llm_replay)
    replay_seed = metadata.get("seed")
    if type(replay_seed) is not int:
        raise LLMExecutionLogError(
            f"LLM replay log has an invalid seed: {replay_seed!r}"
        )
    if args.seed is not None and args.seed != replay_seed:
        raise LLMExecutionLogError(
            f"--seed {args.seed} does not match replay log seed {replay_seed}"
        )
    args.seed = replay_seed


def _new_run_id() -> str:
    """Return a stable artifact id shared by all files from one CLI run."""
    return datetime.now().strftime("%Y%m%d_%H%M%S_%f")


def _build_run_artifact_path(
    spec_inputs: SpecInputs, conf, artifact: str, suffix: str, run_id: str
) -> Path:
    """Return the per-run artifact path for the given artifact kind."""
    return conf.get_results_dir() / f"{spec_inputs.specname}.{artifact}.{run_id}.{suffix}"


def _build_tlc_output_log_path(spec_inputs: SpecInputs, conf, run_id: str) -> Path:
    """Return the per-run TLC transcript file path."""
    return _build_run_artifact_path(spec_inputs, conf, "tlc", "log", run_id)


def _build_debug_bundle_path(spec_inputs: SpecInputs, conf, run_id: str) -> Path:
    """Return the per-run debug bundle path."""
    return _build_run_artifact_path(spec_inputs, conf, "debug", "json", run_id)


def _build_run_log_path(spec_inputs: SpecInputs, conf, run_id: str) -> Path:
    """Return the per-run application log path."""
    return _build_run_artifact_path(spec_inputs, conf, "run", "log", run_id)


def _start_tlc_output_capture(spec_inputs: SpecInputs, conf, run_id: str) -> Path:
    """Create the TLC transcript file, announce its location, and return it."""
    output_path = _build_tlc_output_log_path(spec_inputs, conf, run_id)
    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.touch(exist_ok=True)
    set_tlc_output_capture_path(output_path)
    logging.info("TLC transcript is being written to %s", output_path)
    return output_path


def _log_tlc_output_location(output_path: Path) -> None:
    """Log the TLC transcript location after a run if any TLC output was captured."""
    if not output_path.exists() or output_path.stat().st_size == 0:
        return
    logging.info("TLC transcript saved to %s", output_path)


def _start_run_log_capture(spec_inputs: SpecInputs, conf, run_id: str) -> tuple[Path, logging.Handler]:
    """Attach a per-run application log file and return its path and handler."""
    output_path = _build_run_log_path(spec_inputs, conf, run_id)
    output_path.parent.mkdir(parents=True, exist_ok=True)
    handler = logging.FileHandler(output_path)
    handler.setLevel(logging.DEBUG)
    handler.setFormatter(
        logging.Formatter("%(asctime)s [%(levelname)s] %(message)s")
    )
    logging.getLogger().addHandler(handler)
    logging.info("Run log is being written to %s", output_path)
    return output_path, handler


def _stop_run_log_capture(handler: logging.Handler) -> None:
    """Detach and close the per-run application log handler."""
    root_logger = logging.getLogger()
    root_logger.removeHandler(handler)
    handler.close()


def _replace_arg_value(argv: Sequence[str], flag: str, value: str) -> list[str]:
    """Return argv with a CLI option rewritten to the provided value."""
    rewritten: list[str] = []
    idx = 0
    replaced = False
    while idx < len(argv):
        token = argv[idx]
        if token == flag:
            rewritten.extend([flag, value])
            idx += 2
            replaced = True
            continue
        rewritten.append(token)
        idx += 1
    if not replaced:
        rewritten.extend([flag, value])
    return rewritten


def _ensure_flag(argv: Sequence[str], flag: str) -> list[str]:
    """Return argv with a boolean CLI flag ensured once."""
    if flag in argv:
        return list(argv)
    return [*argv, flag]


def _build_debug_rerun_command(
    spec_inputs: SpecInputs, run_settings: RunSettings
) -> str:
    """Return a shell-safe rerun command with explicit debug-friendly flags."""
    rerun_args = _replace_arg_value(
        sys.argv[1:], "--spec", str(spec_inputs.spec_path.resolve())
    )
    rerun_args = _replace_arg_value(rerun_args, "--seed", str(run_settings.seed))
    if run_settings.use_apalache and run_settings.apalache_heap_gb is not None:
        rerun_args = _replace_arg_value(
            rerun_args, "--apalache-heap-gb", str(run_settings.apalache_heap_gb)
        )
    for flag in ("--debug", "--trace-tlc", "--no-cleanup"):
        rerun_args = _ensure_flag(rerun_args, flag)
    command = [sys.executable, str(PROJECT_ROOT / "i3dp_cli.py"), *rerun_args]
    return shlex.join(command)


def _collect_debug_environment() -> dict[str, str]:
    """Return non-secret environment overrides relevant to reproducing a run."""
    tracked_vars = (
        "GEN_TLA_DIR",
        "I3DP_LLM_PROVIDER",
        "I3DP_OUTPUT_DIR",
        "I3DP_TLC_SUPPORTS_CHECK_ALL_INVARIANTS",
        "I3DP_TLC_SUPPORTS_NO_GENERATE_SPEC_TE",
        "JAVA_EXE",
        "JAVA_HOME",
        "RESULTS_DIR",
        "STATES_DIR",
        "TLA2TOOLS_JAR",
        "TLC_MAX_SET_SIZE",
        "TMP_DIR",
    )
    return {name: os.environ[name] for name in tracked_vars if name in os.environ}


def _persist_debug_bundle(bundle_path: Path, bundle: dict[str, Any]) -> None:
    """Write the debug bundle JSON to disk."""
    bundle_path.parent.mkdir(parents=True, exist_ok=True)
    with bundle_path.open("w", encoding="utf-8") as handle:
        json.dump(bundle, handle, indent=2, sort_keys=True)
        handle.write("\n")


def _tail_file_lines(path: Path, max_lines: int = 40) -> list[str]:
    """Return the last lines of a text file, if available."""
    if not path.exists():
        return []
    tail: collections.deque[str] = collections.deque(maxlen=max_lines)
    with path.open(encoding="utf-8", errors="replace") as handle:
        for line in handle:
            tail.append(line.rstrip("\n"))
    return list(tail)


def _summarize_artifact(path: Path) -> dict[str, Any]:
    """Return a small metadata summary for one debug artifact."""
    exists = path.exists()
    return {
        "path": str(path),
        "exists": exists,
        "size_bytes": path.stat().st_size if exists else 0,
    }


def _summarize_invgen(invgen: InductiveInvGen) -> dict[str, Any]:
    """Return effective runtime settings derived from the invgen instance."""
    return {
        "specdir": invgen.specdir,
        "specname": invgen.specname,
        "seed": invgen.seed,
        "tlc_workers": invgen.tlc_workers,
        "safety": invgen.safety,
        "typeok": invgen.typeok,
        "state_constraint": invgen.state_constraint,
        "quant_inv": invgen.quant_inv,
        "model_consts": invgen.model_consts,
        "symmetry": invgen.symmetry,
        "use_apalache": invgen.use_apalache,
        "llm_model_name": invgen.llm_model_name,
    }


def _summarize_result(invgen: InductiveInvGen) -> dict[str, Any]:
    """Return run result details useful for debugging."""
    return {
        "inductive_invariant_found": invgen.is_inv_inductive(),
        "strengthening_conjunct_count": len(invgen.strengthening_conjuncts),
        "push_successes": getattr(invgen, "push_successes", 0),
        "push_failures": getattr(invgen, "push_failures", 0),
        "proof_obligations_solved": getattr(invgen, "proof_obligations_solved", 0),
        "blocked_obligations": getattr(invgen, "blocked_obligations", 0),
        "admitted_clauses": getattr(invgen, "admitted_clauses", 0),
        "total_duration_secs": invgen.total_duration_secs,
        "stats": invgen.get_stats_obj(),
    }


def _build_failure_summary(error: Exception) -> dict[str, Any]:
    """Return a structured exception summary for the debug bundle."""
    summary = {
        "type": type(error).__name__,
        "message": str(error),
    }
    if isinstance(error, TLCError):
        summary["tlc_output_tail"] = error.tlc_output[-40:]
    return summary


def _build_debug_bundle(
    args: argparse.Namespace,
    spec_inputs: SpecInputs,
    run_settings: RunSettings,
    conf,
    run_id: str,
    tlc_output_path: Path,
    run_log_path: Path,
    started_at: datetime,
) -> tuple[Path, dict[str, Any]]:
    """Return the initial structured debug bundle for agent-friendly triage."""
    bundle_path = _build_debug_bundle_path(spec_inputs, conf, run_id)
    config_path = Path(spec_inputs.specdir) / f"{spec_inputs.specname}.config.json"
    bundle = {
        "argv": sys.argv,
        "cwd": str(Path.cwd()),
        "pid": os.getpid(),
        "project_root": str(PROJECT_ROOT),
        "python_executable": sys.executable,
        "run": {
            "id": run_id,
            "status": "running",
            "started_at": started_at.astimezone().isoformat(),
            "cleanup_enabled": not args.no_cleanup,
        },
        "system": {
            "platform": platform.platform(),
            "python_version": sys.version,
        },
        "spec": {
            "requested": args.spec,
            "resolved": str(spec_inputs.spec_path),
            "name": spec_inputs.specname,
            "directory": spec_inputs.specdir,
            "config_path": str(config_path),
        },
        "run_settings": {
            "seed": run_settings.seed,
            "seed_source": (
                "cli" if run_settings.requested_seed is not None else "generated"
            ),
            "tlc_workers": run_settings.tlc_workers,
            "llm_model_name": run_settings.llm_model_name,
            "llm_record": args.llm_record,
            "llm_replay": args.llm_replay,
            "status_ui": run_settings.status_ui,
            "use_apalache": run_settings.use_apalache,
            "force_tlc": run_settings.force_tlc,
            "requested_apalache_heap_gb": run_settings.requested_apalache_heap_gb,
            "apalache_heap_gb": run_settings.apalache_heap_gb,
            "apalache_heap_source": run_settings.apalache_heap_source,
            "detected_total_ram_gb": run_settings.detected_total_ram_gb,
            "trace_tlc": args.trace_tlc,
            "debug": args.debug,
            "no_cleanup": args.no_cleanup,
            "no_parallel_queries": args.no_parallel_queries,
            "tlc_pool_size": args.tlc_pool_size,
        },
        "resolved_config": {
            "java_exe": conf.java_exe,
            "tla2tools_jar": str(conf.tla2tools_jar_path),
            "gen_tla_dir": str(conf.get_gen_tla_dir()),
            "states_dir": str(conf.get_states_dir()),
            "results_dir": str(conf.get_results_dir()),
            "tmp_dir": str(conf.get_tmp_dir()),
            "tlc_supports_check_all_invariants": (
                conf.tlc_supports_check_all_invariants
            ),
            "tlc_supports_no_generate_spec_te": (
                conf.tlc_supports_no_generate_spec_te
            ),
        },
        "artifacts": {
            "debug_bundle": str(bundle_path),
            "run_log": str(run_log_path),
            "tlc_transcript": str(tlc_output_path),
            "rerun_command": _build_debug_rerun_command(spec_inputs, run_settings),
        },
        "agent_debug": {
            "open_first": [
                str(bundle_path),
                str(run_log_path),
                str(tlc_output_path),
            ],
            "artifact_roles": {
                "debug_bundle": "Resolved configuration, run outcome, failure summary, and artifact tails.",
                "run_log": "I3DP/IC3/LLM/control-flow logs emitted by the Python process.",
                "tlc_transcript": "Exact TLC commands plus raw TLC stdout/stderr.",
            },
        },
        "environment_overrides": _collect_debug_environment(),
        "spec_config": spec_inputs.spec_config,
    }
    _persist_debug_bundle(bundle_path, bundle)
    logging.info("Debug bundle saved to %s", bundle_path)
    logging.info("Reproduce with: %s", bundle["artifacts"]["rerun_command"])
    return bundle_path, bundle


def _finalize_debug_bundle(
    bundle_path: Path,
    bundle: dict[str, Any],
    *,
    args: argparse.Namespace,
    started_at: datetime,
    ended_at: datetime,
    tlc_output_path: Path,
    run_log_path: Path,
    invgen: Optional[InductiveInvGen] = None,
    error: Optional[Exception] = None,
) -> None:
    """Update the debug bundle with final run outcome and artifact summaries."""
    bundle["run"].update(
        {
            "status": "failed" if error is not None else "completed",
            "ended_at": ended_at.astimezone().isoformat(),
            "duration_secs": round((ended_at - started_at).total_seconds(), 3),
            "exit_code": 1 if error is not None else 0,
        }
    )
    if invgen is not None:
        bundle["resolved_run"] = _summarize_invgen(invgen)
        bundle["result"] = _summarize_result(invgen)
    if error is not None:
        bundle["failure"] = _build_failure_summary(error)
    bundle["artifacts"].update(
        {
            "run_log_summary": _summarize_artifact(run_log_path),
            "tlc_transcript_summary": _summarize_artifact(tlc_output_path),
        }
    )
    bundle["artifact_tails"] = {
        "run_log_tail": _tail_file_lines(run_log_path, max_lines=60),
        "tlc_transcript_tail": _tail_file_lines(tlc_output_path, max_lines=60),
    }
    bundle["agent_debug"]["suggested_next_step"] = (
        "Open the run log for I3DP-side control flow, then inspect the TLC transcript for exact commands and raw TLC output."
    )
    if args.trace_tlc:
        bundle["agent_debug"]["suggested_next_step"] += (
            " The same TLC transcript was also echoed to the terminal because --trace-tlc was enabled."
        )
    _persist_debug_bundle(bundle_path, bundle)
    logging.info("Debug bundle updated with final status at %s", bundle_path)


def _log_failed_tlc_output(error: TLCError) -> None:
    """Emit failed TLC output so agents can debug without enabling debug logging."""
    if error.tlc_output:
        logging.error("Failed TLC run output follows:")
        for line in error.tlc_output:
            logging.error("[failed tlc] %s", line)
    capture_path = get_tlc_output_capture_path()
    if capture_path is not None:
        logging.error("Failed TLC transcript: %s", capture_path)


def _load_spec_inputs(args: argparse.Namespace) -> SpecInputs:
    spec_path = _resolve_spec_path(args.spec).resolve()
    specname = spec_path.name
    specdir = str(spec_path.parent)
    spec_config_file = Path(specdir) / f"{specname}.config.json"
    if not spec_config_file.exists():
        logging.error(f"Spec configuration file not found: {spec_config_file}")
        sys.exit(1)
    with open(spec_config_file) as fcfg:
        spec_config = json.load(fcfg)
    return SpecInputs(
        spec_path=spec_path,
        specname=specname,
        specdir=specdir,
        spec_config=spec_config,
    )


def _resolve_use_apalache(
    spec_inputs: SpecInputs, run_settings: RunSettings
) -> RunSettings:
    if run_settings.force_tlc:
        return replace(
            run_settings,
            use_apalache=False,
            apalache_heap_gb=None,
            apalache_heap_source="disabled",
        )
    return replace(run_settings, use_apalache=True)


def _validate_run_settings(
    spec_inputs: SpecInputs, run_settings: RunSettings
) -> None:
    if not run_settings.force_tlc:
        return
    if spec_inputs.specname not in ALL_TLC_UNSUPPORTED_SPECS:
        return
    logging.error(
        "Spec %s does not support --tlc (all-TLC mode). Use the default Apalache mode instead.",
        spec_inputs.specname,
    )
    sys.exit(2)


def _detect_total_ram_bytes() -> Optional[int]:
    """Return the machine's total physical RAM in bytes when detectable."""
    try:
        page_size = os.sysconf("SC_PAGE_SIZE")
        phys_pages = os.sysconf("SC_PHYS_PAGES")
        total = int(page_size) * int(phys_pages)
        if total > 0:
            return total
    except (AttributeError, OSError, ValueError):
        pass

    if platform.system() == "Darwin":
        try:
            completed = subprocess.run(
                ["sysctl", "-n", "hw.memsize"],
                capture_output=True,
                check=False,
                text=True,
            )
        except OSError:
            return None
        if completed.returncode == 0:
            try:
                total = int(completed.stdout.strip())
            except ValueError:
                return None
            if total > 0:
                return total
    return None


def _resolve_default_apalache_heap_gb(total_ram_gb: Optional[int]) -> tuple[int, str]:
    """Return the default Apalache heap size and its source label."""
    if total_ram_gb is None or total_ram_gb <= 0:
        return 12, "auto-fallback"
    return min(12, max(4, total_ram_gb // 2)), "auto-cap"


def _resolve_apalache_heap_settings(run_settings: RunSettings) -> RunSettings:
    """Resolve the effective Apalache heap size for this run."""
    if not run_settings.use_apalache:
        return run_settings

    total_ram_bytes = _detect_total_ram_bytes()
    total_ram_gb = (
        max(1, total_ram_bytes // (1024**3)) if total_ram_bytes is not None else None
    )

    if run_settings.requested_apalache_heap_gb is not None:
        resolved_heap_gb = run_settings.requested_apalache_heap_gb
        source = "cli"
    else:
        resolved_heap_gb, source = _resolve_default_apalache_heap_gb(total_ram_gb)

    logging.info(
        "Resolved Apalache heap: requested=%s total_ram_gb=%s resolved=%dg source=%s",
        (
            str(run_settings.requested_apalache_heap_gb)
            if run_settings.requested_apalache_heap_gb is not None
            else "auto"
        ),
        str(total_ram_gb) if total_ram_gb is not None else "unknown",
        resolved_heap_gb,
        source,
    )
    return replace(
        run_settings,
        apalache_heap_gb=resolved_heap_gb,
        apalache_heap_source=source,
        detected_total_ram_gb=total_ram_gb,
    )


def _iter_spec_candidates(spec: str) -> list[Path]:
    raw = Path(spec)
    candidates = [raw]
    repo_relative = PROJECT_ROOT / raw
    if repo_relative != raw:
        candidates.append(repo_relative)
    return candidates


def _resolve_spec_path(spec: str) -> Path:
    """Resolve a CLI spec argument to the canonical spec file stem path."""
    for candidate in _iter_spec_candidates(spec):
        if candidate.is_dir():
            spec_name = candidate.name
            config_path = candidate / f"{spec_name}.config.json"
            if config_path.exists():
                return candidate / spec_name

        spec_name = candidate.stem if candidate.suffix else candidate.name
        config_path = candidate.parent / f"{spec_name}.config.json"
        if config_path.exists():
            return candidate.parent / spec_name

    return Path(spec)


def _create_invgen(
    spec_inputs: SpecInputs,
    run_settings: RunSettings,
    conf,
) -> InductiveInvGen:
    spec_config = spec_inputs.spec_config

    return InductiveInvGen(
        specdir=spec_inputs.specdir,
        specname=spec_inputs.specname,
        safety=spec_config.get("safety", "Safety"),
        constants=spec_config["constants"],
        state_constraint=spec_config.get(
            "constraint", spec_config.get("state_constraint", "")
        ),
        quant_inv=spec_config.get("quant_inv", ""),
        model_consts=spec_config.get("model_consts", ""),
        symmetry=spec_config.get("symmetry", False),
        typeok=spec_config.get("typeok", "TypeOK"),
        seed=run_settings.seed,
        tlc_workers=run_settings.tlc_workers,
        java_exe=conf.java_exe,
        llm_model_name=run_settings.llm_model_name,
        status_ui=run_settings.status_ui,
        use_apalache=run_settings.use_apalache,
        apalache_heap_gb=run_settings.apalache_heap_gb,
    )


def _run_standard_mode(
    args: argparse.Namespace,
    spec_inputs: SpecInputs,
    run_settings: RunSettings,
    conf,
) -> InductiveInvGen:
    invgen = _create_invgen(spec_inputs, run_settings, conf)
    invgen.parallel_queries_enabled = not args.no_parallel_queries
    invgen.tlc_pool_size = max(0, args.tlc_pool_size)

    try:
        invgen.run()
        finish_llm_execution_log()
    except TLCError as e:
        logging.error("TLC failed: %s", e)
        _log_failed_tlc_output(e)
        sys.exit(1)
    finally:
        # Cleanup TLC pool
        if invgen.tlc_pool is not None:
            invgen.tlc_pool.shutdown(wait=True)
            invgen.tlc_pool = None

    logging.info(f"Total time: {round(invgen.total_duration_secs, 2)}s")
    logging.info(
        "Frame push summary: %d succeeded, %d failed.",
        getattr(invgen, "push_successes", 0),
        getattr(invgen, "push_failures", 0),
    )
    if invgen.is_inv_inductive():
        logging.info("Inductive invariant found!")
        logging.info("IndAuto ==")
        logging.info("  /\\ %s", invgen.typeok)
        logging.info("  /\\ %s", invgen.safety)
        for _, inv in invgen.strengthening_conjuncts:
            logging.info("  /\\ %s", inv)
    else:
        logging.info("Inductive invariant NOT found.")
    if args.save_result:
        _save_results(invgen, args.results_dir)
    return invgen


def main():
    """Main entry point for I3DP CLI."""
    args = parse_args()
    _setup_logging(args)
    try:
        _apply_llm_replay_seed(args)
        spec_inputs = _load_spec_inputs(args)
    except LLMExecutionLogError as error:
        logging.error("%s", error)
        sys.exit(2)
    run_settings = RunSettings.from_args(args)
    _validate_run_settings(spec_inputs, run_settings)
    run_settings = _resolve_use_apalache(spec_inputs, run_settings)
    run_settings = _resolve_apalache_heap_settings(run_settings)
    conf = get_config(spec_inputs.specdir)
    if args.java_exe:
        conf.java_exe = args.java_exe
    conf.ensure_directories()
    if args.cleanup_only:
        cleanup.cleanup(spec_inputs.specdir, specname=spec_inputs.specname)
        return
    try:
        configure_llm_execution_log(
            record_path=args.llm_record,
            replay_path=args.llm_replay,
            spec_name=spec_inputs.specname,
            seed=run_settings.seed,
        )
    except LLMExecutionLogError as error:
        logging.error("%s", error)
        sys.exit(2)
    run_id = _new_run_id()
    started_at = datetime.now()
    run_log_path, run_log_handler = _start_run_log_capture(spec_inputs, conf, run_id)
    tlc_output_path = _start_tlc_output_capture(spec_inputs, conf, run_id)
    bundle_path, bundle = _build_debug_bundle(
        args,
        spec_inputs,
        run_settings,
        conf,
        run_id,
        tlc_output_path,
        run_log_path,
        started_at,
    )
    invgen: Optional[InductiveInvGen] = None
    run_error: Optional[Exception] = None
    try:
        if not args.no_cleanup:
            logging.info("Cleaning artifacts from the previous run.")
            cleanup.cleanup(spec_inputs.specdir, specname=spec_inputs.specname)
        invgen = _run_standard_mode(args, spec_inputs, run_settings, conf)
    except TLCError as error:
        run_error = error
    except Exception as error:
        run_error = error
        logging.exception("I3DP failed with an unexpected exception.")
    finally:
        ended_at = datetime.now()
        _finalize_debug_bundle(
            bundle_path,
            bundle,
            args=args,
            started_at=started_at,
            ended_at=ended_at,
            tlc_output_path=tlc_output_path,
            run_log_path=run_log_path,
            invgen=invgen,
            error=run_error,
        )
        _log_tlc_output_location(tlc_output_path)
        set_tlc_output_capture_path(None)
        _stop_run_log_capture(run_log_handler)
    if run_error is not None:
        sys.exit(1)


if __name__ == "__main__":
    main()
