import json
import logging
import os
import re
import shlex
import shutil
import subprocess
import uuid
from pathlib import Path
from typing import Any, Iterable, Optional, Sequence, Set

from .utils import CTI


_SET_AS_FUN_CONTEXT_HELPERS = {
    ("log",): "I3DPSetAsFunLog",
    ("log", "value"): "I3DPSetAsFunLogEntryMap",
    ("executed",): "I3DPSetAsFunExecuted",
    ("crtInst",): "I3DPSetAsFunCrtInst",
    ("leaderOfInst",): "I3DPSetAsFunLeaderOfInst",
    ("committed",): "I3DPSetAsFunCommitted",
    ("preparing",): "I3DPSetAsFunPreparing",
}

_SET_AS_FUN_CALL_RE = re.compile(r"\b(SetAsFun|I3DPSetAsFun[A-Za-z0-9_]*)\s*\(")
_OUTPUT_DIR_RE = re.compile(r"^Output directory:\s+(?P<path>\S.*)$")


class ApalacheError(Exception):
    """Raised when Apalache fails to execute a query successfully."""

    def __init__(
        self,
        message: str,
        *,
        stdout_lines: Optional[list[str]] = None,
        stderr_lines: Optional[list[str]] = None,
        run_dir: Optional[Path] = None,
    ) -> None:
        super().__init__(message)
        self.stdout_lines = stdout_lines or []
        self.stderr_lines = stderr_lines or []
        self.run_dir = run_dir


def _resolve_apalache_exe(apalache_exe: Optional[str]) -> str:
    if apalache_exe:
        return apalache_exe
    env_exe = os.environ.get("APALACHE_EXE")
    if env_exe:
        return env_exe
    path_exe = shutil.which("apalache-mc")
    if path_exe:
        return path_exe
    return "apalache-mc"


def _set_as_fun_helper_name(context: tuple[str, ...]) -> str:
    return _SET_AS_FUN_CONTEXT_HELPERS.get(context, "SetAsFun")


def _set_as_fun_helper_def(name: str) -> list[str]:
    return [
        r"\* @type: (Set(<<a, b>>)) => (a -> b);",
        f"{name}(ss) ==",
        "    [i3dpSetAsFunKey \\in {i3dpSetAsFunPair[1] : i3dpSetAsFunPair \\in ss}",
        "        |-> (CHOOSE i3dpSetAsFunPair \\in ss : i3dpSetAsFunPair[1] = i3dpSetAsFunKey)[2]]",
    ]


def extract_set_as_fun_helpers(exprs: Sequence[Optional[str]]) -> list[str]:
    helper_names = {
        match.group(1)
        for expr in exprs
        if expr
        for match in _SET_AS_FUN_CALL_RE.finditer(expr)
    }
    return sorted(helper_names)


def render_set_as_fun_helper_defs(helper_names: Iterable[str]) -> list[str]:
    lines: list[str] = []
    for helper_name in sorted(set(helper_names)):
        lines.extend(_set_as_fun_helper_def(helper_name))
        lines.append("")
    if lines:
        lines.pop()
    return lines


def _itf_json_val_to_tla_val(
    itf_val: Any, *, context: tuple[str, ...] = ()
) -> str:
    if isinstance(itf_val, bool):
        return "TRUE" if itf_val else "FALSE"
    if isinstance(itf_val, str):
        if itf_val.startswith("ModelValue_"):
            return itf_val.replace("ModelValue_", "")
        return json.dumps(itf_val)
    if isinstance(itf_val, (int, float)):
        return str(itf_val)
    if not isinstance(itf_val, dict):
        raise ValueError(f"Unsupported ITF value: {itf_val!r}")
    if "#set" in itf_val:
        members = sorted(
            _itf_json_val_to_tla_val(item, context=context + ("item",))
            for item in itf_val["#set"]
        )
        return "{" + ",".join(members) + "}"
    if "#tup" in itf_val:
        members = [
            _itf_json_val_to_tla_val(item, context=context + ("item",))
            for item in itf_val["#tup"]
        ]
        return "<<" + ",".join(members) + ">>"
    if "#seq" in itf_val:
        members = [
            _itf_json_val_to_tla_val(item, context=context + ("item",))
            for item in itf_val["#seq"]
        ]
        return "<<" + ",".join(members) + ">>"
    if "#bigint" in itf_val:
        return str(itf_val["#bigint"])
    if "#map" in itf_val:
        pairs = []
        for key, value in itf_val["#map"]:
            pairs.append(
                "<<"
                f"{_itf_json_val_to_tla_val(key, context=context + ('key',))},"
                f"{_itf_json_val_to_tla_val(value, context=context + ('value',))}"
                ">>"
            )
        helper_name = _set_as_fun_helper_name(context)
        return f"{helper_name}(" + "{" + ",".join(pairs) + "})"
    if "#rec" in itf_val:
        fields = []
        for key in sorted(itf_val["#rec"].keys()):
            field_value = _itf_json_val_to_tla_val(
                itf_val["#rec"][key], context=context + (key,)
            )
            fields.append(f"{key} |-> {field_value}")
        return "[" + ", ".join(fields) + "]"
    if all(isinstance(key, str) for key in itf_val.keys()):
        fields = []
        for key in sorted(itf_val.keys()):
            field_value = _itf_json_val_to_tla_val(
                itf_val[key], context=context + (key,)
            )
            fields.append(f"{key} |-> {field_value}")
        return "[" + ", ".join(fields) + "]"
    raise ValueError(f"Unsupported ITF value: {itf_val!r}")


def parse_itf_trace(path: str | Path) -> Set[CTI]:
    """Parse one Apalache ITF trace file into CTI objects."""
    trace_path = Path(path)
    with trace_path.open(encoding="utf-8") as handle:
        payload = json.load(handle)

    state_vars = list(payload.get("vars", []))
    states = list(payload.get("states", []))
    trace_states: list[tuple[str, list[str]]] = []
    for state in states:
        state_lines = []
        for var_name in state_vars:
            if var_name == "i3dpQueryStep":
                continue
            if var_name not in state:
                continue
            state_lines.append(
                f"/\\ {var_name} = "
                f"{_itf_json_val_to_tla_val(state[var_name], context=(var_name,))}"
            )
        if state_lines:
            trace_states.append((" ".join(state_lines), state_lines))

    if not trace_states:
        return set()
    if len(trace_states) == 1:
        state_str, state_lines = trace_states[0]
        return {CTI(cti_str=state_str, cti_lines=state_lines)}

    pre_state, pre_lines = trace_states[-2]
    post_state, post_lines = trace_states[-1]
    return {
        CTI(
            cti_str=pre_state,
            cti_lines=pre_lines,
            post_cti_str=post_state,
            post_cti_lines=post_lines,
        )
    }


def run_apalache_query(
    *,
    specdir: str | Path,
    module_path: str | Path,
    cfg_path: str | Path,
    init_name: str,
    next_name: str,
    invariant_name: str,
    apalache_exe: Optional[str] = None,
    out_dir: Optional[str | Path] = None,
    apalache_heap_gb: Optional[int] = None,
) -> Set[CTI]:
    """Run an Apalache one-step query and return parsed witness CTIs."""
    return run_apalache_check(
        specdir=specdir,
        module_path=module_path,
        cfg_path=cfg_path,
        init_name=init_name,
        next_name=next_name,
        invariant_name=invariant_name,
        apalache_exe=apalache_exe,
        out_dir=out_dir,
        apalache_heap_gb=apalache_heap_gb,
        length=1,
        max_error=1,
    )


def run_apalache_check(
    *,
    specdir: str | Path,
    module_path: str | Path,
    cfg_path: str | Path,
    init_name: str,
    next_name: str,
    invariant_name: str,
    apalache_exe: Optional[str] = None,
    out_dir: Optional[str | Path] = None,
    apalache_heap_gb: Optional[int] = None,
    length: int = 1,
    max_error: int = 1,
) -> Set[CTI]:
    """Run an Apalache bounded check and return parsed witness CTIs."""
    specdir_path = Path(specdir).resolve()
    module_path = Path(module_path).resolve()
    cfg_path = Path(cfg_path).resolve()
    out_dir_path = (
        Path(out_dir).resolve() if out_dir is not None else specdir_path / "_apalache-out"
    )
    out_dir_path.mkdir(parents=True, exist_ok=True)
    run_id = f"{module_path.stem}_{uuid.uuid4().hex}"
    apalache_bin = _resolve_apalache_exe(apalache_exe)

    cmd = [
        apalache_bin,
        f"--out-dir={out_dir_path}",
        f"--run-dir={run_id}",
        "check",
        "--no-deadlock",
        f"--length={max(1, length)}",
        f"--max-error={max(1, max_error)}",
        f"--config={cfg_path}",
        f"--init={init_name}",
        f"--next={next_name}",
        f"--inv={invariant_name}",
        str(module_path),
    ]
    env = os.environ.copy()
    if apalache_heap_gb is not None:
        existing_jvm_args = env.get("JVM_ARGS", "")
        try:
            existing_tokens = shlex.split(existing_jvm_args)
        except ValueError:
            existing_tokens = existing_jvm_args.split()
        filtered_tokens = [
            token
            for token in existing_tokens
            if not token.startswith("-Xmx")
            and not token.startswith("-XX:MaxRAMPercentage")
        ]
        env["JVM_ARGS"] = " ".join([f"-Xmx{apalache_heap_gb}g", *filtered_tokens]).strip()
    logging.debug("Apalache command: %s", subprocess.list2cmdline(cmd))
    if env.get("JVM_ARGS"):
        logging.debug("Apalache JVM_ARGS: %s", env["JVM_ARGS"])
    completed = subprocess.run(
        cmd,
        cwd=specdir_path,
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )
    stdout_lines = completed.stdout.splitlines()
    stderr_lines = completed.stderr.splitlines()
    run_dir_candidates: list[Path] = []
    reported_run_dir: Optional[Path] = None
    for line in stdout_lines:
        match = _OUTPUT_DIR_RE.match(line.strip())
        if match:
            reported_run_dir = Path(match.group("path")).resolve()
            break
    if reported_run_dir is not None and reported_run_dir.is_dir():
        run_dir_candidates.append(reported_run_dir)
    requested_run_dir = out_dir_path / run_id
    if requested_run_dir.is_dir() and requested_run_dir not in run_dir_candidates:
        run_dir_candidates.append(requested_run_dir)
    if not run_dir_candidates:
        module_output_dir = out_dir_path / module_path.name
        if module_output_dir.is_dir():
            run_dir_candidates.extend(
                sorted(
                    (path for path in module_output_dir.iterdir() if path.is_dir()),
                    key=lambda path: path.stat().st_mtime,
                    reverse=True,
                )
            )
    for run_dir_path in run_dir_candidates:
        trace_files = sorted(run_dir_path.glob("violation*.itf.json"))
        if trace_files:
            return parse_itf_trace(trace_files[0])
    if completed.returncode == 0:
        return set()

    run_dir_path = run_dir_candidates[0] if run_dir_candidates else requested_run_dir
    detailed_log = run_dir_path / "detailed.log"
    detail_hint = (
        f" detailed_log={detailed_log}" if detailed_log.exists() else ""
    )
    raise ApalacheError(
        f"Apalache query failed with exit code {completed.returncode}.{detail_hint}",
        stdout_lines=stdout_lines,
        stderr_lines=stderr_lines,
        run_dir=run_dir_path,
    )
