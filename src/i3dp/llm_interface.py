import os
import re
import json
import hashlib
import logging
import subprocess
from datetime import datetime, timezone
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import List, Optional, Tuple, Any, Dict

try:
    from openai import OpenAI
except ImportError:  # pragma: no cover - exercised in dependency-light test envs.
    OpenAI = None  # type: ignore[assignment]

try:
    from filelock import FileLock
except ImportError:  # pragma: no cover - exercised in dependency-light test envs.
    FileLock = None  # type: ignore[assignment]

if not logging.getLogger().handlers:
    logging.basicConfig(stream=sys.stdout, format="%(message)s", level=logging.INFO)


LLM_EXECUTION_LOG_FORMAT = "i3dp-llm-execution-log"
LLM_EXECUTION_LOG_VERSION = 1


class LLMExecutionLogError(RuntimeError):
    """Raised when an LLM execution log cannot be recorded or replayed safely."""


class LLMReplayExhaustedError(LLMExecutionLogError):
    """Raised when replay requests a completion beyond the recorded sequence."""


class ClaudeCodeError(RuntimeError):
    """Raised when the Claude Code CLI cannot return a completion."""


@dataclass
class _LLMExecutionLogState:
    mode: str
    path: Path
    entries: List[Dict[str, Any]]
    next_index: int = 0


_llm_execution_log_state: Optional[_LLMExecutionLogState] = None


def _prompt_sha256(prompt: str) -> str:
    return hashlib.sha256(prompt.encode("utf-8")).hexdigest()


def _read_execution_log_lines(path: Path) -> List[Dict[str, Any]]:
    try:
        with path.open(encoding="utf-8") as handle:
            lines = [line for line in handle if line.strip()]
    except OSError as e:
        raise LLMExecutionLogError(
            f"Could not read LLM execution log {path}: {e}"
        ) from e

    if not lines:
        raise LLMExecutionLogError(f"LLM execution log is empty: {path}")

    entries = []
    for line_number, line in enumerate(lines, 1):
        try:
            entry = json.loads(line)
        except json.JSONDecodeError as e:
            raise LLMExecutionLogError(
                f"Invalid JSON on line {line_number} of LLM execution log {path}: {e}"
            ) from e
        if not isinstance(entry, dict):
            raise LLMExecutionLogError(
                f"Line {line_number} of LLM execution log {path} is not an object"
            )
        entries.append(entry)
    return entries


def read_llm_execution_log_metadata(log_path: str) -> Dict[str, Any]:
    """Read and validate the metadata entry from an LLM execution log."""
    path = Path(log_path).expanduser().resolve()
    entries = _read_execution_log_lines(path)
    metadata = entries[0]
    if (
        metadata.get("type") != "metadata"
        or metadata.get("format") != LLM_EXECUTION_LOG_FORMAT
        or metadata.get("version") != LLM_EXECUTION_LOG_VERSION
    ):
        raise LLMExecutionLogError(
            f"Unsupported LLM execution log format or version: {path}"
        )
    return metadata


def configure_llm_execution_log(
    *,
    record_path: Optional[str] = None,
    replay_path: Optional[str] = None,
    spec_name: str,
    seed: int,
) -> None:
    """Configure one process-wide LLM recording or replay session."""
    global _llm_execution_log_state

    if record_path and replay_path:
        raise LLMExecutionLogError(
            "LLM recording and replay cannot be enabled at the same time"
        )

    _llm_execution_log_state = None
    if not record_path and not replay_path:
        return

    if replay_path:
        path = Path(replay_path).expanduser().resolve()
        entries = _read_execution_log_lines(path)
        metadata = read_llm_execution_log_metadata(str(path))
        recorded_spec = metadata.get("spec_name")
        recorded_seed = metadata.get("seed")
        if recorded_spec != spec_name:
            raise LLMExecutionLogError(
                f"LLM replay log is for spec {recorded_spec!r}, not {spec_name!r}"
            )
        if recorded_seed != seed:
            raise LLMExecutionLogError(
                f"LLM replay log uses seed {recorded_seed!r}, not {seed!r}"
            )

        completions = entries[1:]
        for index, entry in enumerate(completions):
            if (
                entry.get("type") != "completion"
                or entry.get("sequence") != index
                or not isinstance(entry.get("model"), str)
                or not isinstance(entry.get("prompt"), str)
                or not isinstance(entry.get("response"), str)
                or entry.get("prompt_sha256")
                != _prompt_sha256(entry.get("prompt", ""))
            ):
                raise LLMExecutionLogError(
                    f"Invalid completion entry {index} in LLM replay log {path}"
                )
        _llm_execution_log_state = _LLMExecutionLogState(
            mode="replay",
            path=path,
            entries=completions,
        )
        logging.info(
            "Replaying %d recorded LLM completions from %s",
            len(completions),
            path,
        )
        return

    path = Path(record_path or "").expanduser().resolve()
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("x", encoding="utf-8") as handle:
            handle.write(
                json.dumps(
                    {
                        "type": "metadata",
                        "format": LLM_EXECUTION_LOG_FORMAT,
                        "version": LLM_EXECUTION_LOG_VERSION,
                        "spec_name": spec_name,
                        "seed": seed,
                    },
                    ensure_ascii=False,
                )
                + "\n"
            )
    except FileExistsError as e:
        raise LLMExecutionLogError(
            f"Refusing to overwrite existing LLM execution log: {path}"
        ) from e
    except OSError as e:
        raise LLMExecutionLogError(
            f"Could not create LLM execution log {path}: {e}"
        ) from e

    _llm_execution_log_state = _LLMExecutionLogState(
        mode="record",
        path=path,
        entries=[],
    )
    logging.info("Recording LLM completions to %s", path)


def finish_llm_execution_log() -> None:
    """Verify that replay consumed the complete recorded execution."""
    state = _llm_execution_log_state
    if state is None or state.mode != "replay":
        return
    remaining = len(state.entries) - state.next_index
    if remaining:
        raise LLMExecutionLogError(
            f"LLM replay finished with {remaining} unused completion(s) in {state.path}"
        )
    logging.info(
        "LLM replay consumed all %d recorded completions", len(state.entries)
    )


def _replay_llm_completion(prompt: str) -> Optional[str]:
    state = _llm_execution_log_state
    if state is None or state.mode != "replay":
        return None
    if state.next_index >= len(state.entries):
        raise LLMReplayExhaustedError(
            f"LLM replay requested completion {state.next_index}, but {state.path} "
            f"contains only {len(state.entries)} completion(s)"
        )

    entry = state.entries[state.next_index]
    expected_digest = entry["prompt_sha256"]
    actual_digest = _prompt_sha256(prompt)
    if actual_digest != expected_digest:
        logging.warning(
            "LLM replay prompt mismatch at completion %d: expected %s, got %s; "
            "replaying the recorded response by sequence",
            state.next_index,
            expected_digest,
            actual_digest,
        )
    state.next_index += 1
    logging.info(
        "Replayed LLM completion %d/%d",
        state.next_index,
        len(state.entries),
    )
    return entry["response"]


def _record_llm_completion(model: str, prompt: str, response: str) -> None:
    state = _llm_execution_log_state
    if state is None or state.mode != "record":
        return

    entry = {
        "type": "completion",
        "sequence": state.next_index,
        "model": model,
        "prompt_sha256": _prompt_sha256(prompt),
        "prompt": prompt,
        "response": response,
    }
    try:
        with state.path.open("a", encoding="utf-8") as handle:
            handle.write(json.dumps(entry, ensure_ascii=False) + "\n")
            handle.flush()
    except OSError as e:
        raise LLMExecutionLogError(
            f"Could not append to LLM execution log {state.path}: {e}"
        ) from e
    state.next_index += 1


def _normalize_ws(s: str) -> str:
    """Collapse whitespace and strip."""
    return re.sub(r"\s+", " ", (s or "").strip())


# Shared bracket-tracking tables used by _read_balanced_until_colon and _split_top_level_commas
_OPENS = {"(": ")", "[": "]", "{": "}"}
_CLOSES = {")": "(", "]": "[", "}": "{"}


def _safe_mkdir(path: str) -> None:
    """Create directory using os.makedirs, ignoring if it exists."""
    try:
        os.makedirs(path, exist_ok=True)
    except Exception as e:
        logging.warning("Failed to create directory %s: %s", path, e)


def _get_file_lock(path: str) -> Optional[Any]:
    """Attempt to acquire file lock, return None if unavailable."""
    if FileLock is None:
        return None
    try:
        return FileLock(path + ".lock")
    except Exception:
        return None


def record_llm_prompt(prompt_text: str, log_path: Optional[str] = None) -> None:
    """Log LLM prompt or response to a file."""
    if log_path is None:
        log_path = os.path.join(os.getcwd(), "llm_prompts.log")

    lock = _get_file_lock(log_path)
    entry = f"\n=== New LLM Prompt or Response ===\n{(prompt_text or '').strip()}\n"

    try:
        if lock:
            with lock:
                with open(log_path, "a", encoding="utf-8") as f:
                    f.write(entry)
        else:
            with open(log_path, "a", encoding="utf-8") as f:
                f.write(entry)
    except Exception as e:
        logging.error("Failed writing llm prompt log: %s", e, exc_info=True)


def _cleanup_tla_formula(inv: str) -> str:
    """Normalize a TLA+ formula returned by the LLM.

    The LLM is prompted to use TLA+ syntax directly, so only a small set of
    fixups are needed in practice:
    - collapse whitespace / strip leading connectives
    - fix double-backslash quantifiers (\\exists -> \E, \\forall -> \A)
    - normalize != / /= to TLA+ #
    """
    s = (inv or "").strip()

    # Fix \notin/\neq broken by JSON \n interpretation BEFORE double-backslash reduction.
    # json.loads turns \n into a real newline, so \notin -> newline+"otin".
    # If we reduce \\ first, a leading \ gets merged and the newline is never fixed.
    s = s.replace("\notin", "\\notin")
    s = s.replace("\neq", "\\neq")

    # Fix double-escaped backslashes from JSON parsing (\\A -> \A, \\in -> \in, etc.)
    # Apply repeatedly to handle multiple layers of escaping.
    while "\\\\" in s:
        s = s.replace("\\\\", "\\")

    # Fix occasional \exists / \forall that slip through despite the prompt
    s = re.sub(r"\\exists\b", r"\\E", s)
    s = re.sub(r"\\forall\b", r"\\A", s)

    # Normalize inequality operators
    s = re.sub(r"\s(!=|/=)\s", " # ", s)

    # Fix bare '/' used as disjunction (LLM writes 'a / b' instead of 'a \/ b').
    # Only replace when surrounded by whitespace and not already part of \/ or /\.
    s = re.sub(r"(?<!\\)(\s)/(\s)(?!\\)", r"\1\\/\2", s)

    # Strip leading connective (LLM sometimes prefixes with /\ or \/)
    s = s.strip()
    if s.startswith("\\/"):
        s = s[2:].strip()
    if s.startswith("/\\"):
        s = s[2:].strip()

    return _normalize_ws(s)


def _strip_code_fences(text: str) -> str:
    """Strip code fences."""
    t = (text or "").strip()
    if t.startswith("```"):
        t = re.sub(r"^```[a-zA-Z0-9_-]*\s*", "", t)
        t = re.sub(r"\s*```$", "", t)
    return t.strip()


def _extract_json_array(text: str) -> Optional[str]:
    """Extract the first balanced [...] from text that parses as a JSON list.

    Iterates over every '[' in the text so that prose brackets like
    '[see below]' before the actual JSON array are skipped.
    Also tries _fix_json_escape_sequences when raw parse fails (handles TLA+
    backslash sequences like \\A, \\in that are invalid JSON escapes).
    """
    s = _strip_code_fences(text)
    for m in re.finditer(r"\[", s):
        start = m.start()
        depth = 0
        for i in range(start, len(s)):
            if s[i] == "[":
                depth += 1
            elif s[i] == "]":
                depth -= 1
                if depth == 0:
                    candidate = s[start : i + 1]
                    try:
                        data = json.loads(candidate)
                        if isinstance(data, list) and any(
                            isinstance(x, dict) for x in data
                        ):
                            return candidate
                    except Exception:
                        pass
                    # Raw parse failed; try after fixing TLA+ escape sequences.
                    try:
                        data = json.loads(_fix_json_escape_sequences(candidate))
                        if isinstance(data, list) and any(
                            isinstance(x, dict) for x in data
                        ):
                            return candidate  # return raw; caller applies fix
                    except Exception:
                        pass
                    break  # not valid JSON even after fix, try next '['
    return None


def _fix_json_escape_sequences(json_str: str) -> str:
    """Escape bare TLA+ backslashes in a JSON array string.

    Matches \\\\ pairs first (keep them), then lone \\ followed by an invalid
    JSON escape character (double it).  This prevents corrupting already-valid
    \\\\A / \\\\in sequences that the LLM emits when it correctly escapes TLA+.
    """
    start = json_str.find("[")
    end = json_str.rfind("]") + 1
    if start < 0 or end <= 0:
        return json_str

    def _fix(m: re.Match) -> str:
        s = m.group(0)
        return s if len(s) == 2 else "\\\\" + s[1:]

    fixed = re.sub(r'\\\\|\\(?!["\\/bfnrtu])', _fix, json_str[start:end])
    return json_str[:start] + fixed + json_str[end:]


def _unescape_jsonish_string(text: str) -> str:
    """Best-effort unescape for JSON-like string fragments."""
    s = (text or "").strip()
    s = s.replace('\\"', '"')
    s = s.replace("\\/", "/")
    return s


def _extract_json_like_items(text: str) -> List[Dict[str, str]]:
    """Extract clause objects from JSON-like arrays with malformed escaping."""
    s = _strip_code_fences(text)
    pattern = re.compile(
        r'\{\s*"(?P<name_key>clause_name|predicate_name)"\s*:\s*"(?P<name>(?:[^"\\]|\\.)*)"\s*,\s*"(?P<clause_key>clause|predicate)"\s*:\s*"(?P<clause>.*?)"\s*\}(?=\s*,|\s*\])',
        re.S,
    )
    items: List[Dict[str, str]] = []
    for match in pattern.finditer(s):
        items.append(
            {
                match.group("name_key"): _unescape_jsonish_string(match.group("name")),
                match.group("clause_key"): _unescape_jsonish_string(
                    match.group("clause")
                ),
            }
        )
    return items


def parse_invariants_from_llm(text: str) -> List[Dict[str, Any]]:
    """Parse invariants from LLM response, returning list of dicts with keys: name, clause, free_vars"""
    out: List[Dict[str, Any]] = []
    try:
        data: List[Any] = []
        arr_str = _extract_json_array(text)
        if arr_str:
            loaded = json.loads(_fix_json_escape_sequences(arr_str))
            if isinstance(loaded, list):
                data = loaded
        if not data:
            data = _extract_json_like_items(text)
            if data:
                logging.warning(
                    "Falling back to tolerant JSON-like clause extraction (%d items)",
                    len(data),
                )
            else:
                logging.warning("No JSON array found in LLM response")
                return out
        for item in data:
            if not isinstance(item, dict):
                continue
            name = item.get("clause_name") or item.get("predicate_name")
            clause = item.get("clause") or item.get("predicate")
            free_vars = item.get("free_vars", [])
            if isinstance(name, str) and isinstance(clause, str):
                clause_cleaned = _cleanup_tla_formula(clause)
                if clause_cleaned:
                    out.append(
                        {"name": name, "clause": clause_cleaned, "free_vars": free_vars}
                    )
    except Exception as e:
        logging.warning("Failed to parse LLM response as JSON: %s", e)
    return out


def _llm_json_items(text: str) -> List[Any]:
    """Extract JSON items list from text."""
    arr = _extract_json_array(text or "")
    if arr:
        try:
            data = json.loads(_fix_json_escape_sequences(arr))
            if isinstance(data, list):
                return data
        except Exception:
            pass
    return _extract_json_like_items(text or "")


def _check_llm_clause_count_or_die(text: str, extracted: List[Dict[str, Any]]) -> None:
    """Validate LLM returned clause count."""
    items = _llm_json_items(text)
    clause_names = [
        it.get("clause_name") or it.get("predicate_name")
        for it in items
        if isinstance(it, dict) and ("clause_name" in it or "predicate_name" in it)
    ]
    returned = len(clause_names)

    if returned == 0:
        clause_names = re.findall(
            r'"(?:clause_name|predicate_name)"\s*:\s*"([^"]+)"', text
        )
        returned = len(clause_names)

    if returned != len(extracted):
        details = {
            "returned_count": returned,
            "extracted_count": len(extracted),
            "returned_names": clause_names,
            "extracted_names": [t["name"] for t in extracted],
        }
        logging.warning(
            "LLM clause count mismatch (using %d/%d extracted)\n%s",
            len(extracted),
            returned,
            json.dumps(details, ensure_ascii=False, indent=2),
        )


def _get_attr_or_key(obj: Any, key: str) -> Any:
    """Return obj[key] for dict-like payloads, else getattr(obj, key, None)."""
    if isinstance(obj, dict):
        return obj.get(key)
    return getattr(obj, key, None)


def _content_to_text(content: Any) -> Optional[str]:
    """Extract text from OpenAI-style content payloads."""
    if content is None:
        return None
    if isinstance(content, str):
        return content
    if isinstance(content, list):
        parts: List[str] = []
        for item in content:
            text = _content_to_text(item)
            if isinstance(text, str) and text.strip():
                parts.append(text)
        return "".join(parts) if parts else None

    text_value = _get_attr_or_key(content, "text")
    if isinstance(text_value, str):
        return text_value

    nested_content = _get_attr_or_key(content, "content")
    if nested_content is not None:
        return _content_to_text(nested_content)

    return None


def _choice_to_text(choice: Any) -> Optional[str]:
    """Extract text from one choice entry."""
    message = _get_attr_or_key(choice, "message")
    if message is not None:
        message_text = _content_to_text(_get_attr_or_key(message, "content"))
        if isinstance(message_text, str):
            return message_text

    text_value = _get_attr_or_key(choice, "text")
    if isinstance(text_value, str):
        return text_value

    return None


def _response_to_text(response: Any) -> Optional[str]:
    """Extract response text across SDK object, dict, and string payloads."""
    if isinstance(response, str):
        return response

    output_text = _get_attr_or_key(response, "output_text")
    if isinstance(output_text, str):
        return output_text

    choices = _get_attr_or_key(response, "choices")
    if isinstance(choices, list):
        for choice in choices:
            choice_text = _choice_to_text(choice)
            if isinstance(choice_text, str):
                return choice_text

    output = _get_attr_or_key(response, "output")
    if isinstance(output, list):
        for item in output:
            item_text = _content_to_text(_get_attr_or_key(item, "content"))
            if isinstance(item_text, str):
                return item_text

    if hasattr(response, "model_dump"):
        try:
            return _response_to_text(response.model_dump())
        except Exception:
            return None

    return None


@dataclass
class QuantifierHit:
    """Quantifier match result."""

    line: int
    col: int
    quantifier: str
    binder_raw: str
    domain: Optional[str]


_Q_RE = re.compile(r"(\\A|\\E|\\forall|\\exists)")
_Q_TEMPLATE_RE = re.compile(r"^\s*(\\A|\\E|\\forall|\\exists)\s+(.*?)(\s*:\s*)$")


def _strip_tla_comment(s: str) -> str:
    """Strip TLA+ comments."""
    idx = s.find("\\*")
    return s if idx < 0 else s[:idx]


def _read_balanced_until_colon(text: str, start: int) -> Tuple[str, int]:
    """Read balanced parentheses until colon."""
    depth = {k: 0 for k in _OPENS}
    i = start
    while i < len(text):
        ch = text[i]
        if ch in _OPENS:
            depth[ch] += 1
        elif ch in _CLOSES:
            op = _CLOSES[ch]
            if depth[op] > 0:
                depth[op] -= 1
        elif ch == ":" and all(v == 0 for v in depth.values()):
            return text[start:i].strip(), i + 1
        i += 1
    return text[start:].strip(), len(text)


def _split_top_level_commas(s: str) -> List[str]:
    """Split by top-level commas."""
    parts: List[str] = []
    depth = {k: 0 for k in _OPENS}
    start = 0
    for i, ch in enumerate(s):
        if ch in _OPENS:
            depth[ch] += 1
        elif ch in _CLOSES:
            op = _CLOSES[ch]
            if depth[op] > 0:
                depth[op] -= 1
        elif ch == "," and all(v == 0 for v in depth.values()):
            parts.append(s[start:i].strip())
            start = i + 1
    tail = s[start:].strip()
    if tail:
        parts.append(tail)
    return [p for p in parts if p]


def _parse_binding_piece(piece: str) -> Tuple[List[str], Optional[str]]:
    """Parse binding piece."""
    b = _normalize_ws(piece)
    m = re.search(r"\s\\in\s", b)
    if not m:
        return re.findall(r"[A-Za-z_][A-Za-z0-9_]*", b), None
    vars_found = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", b[: m.start()].strip())
    domain = b[m.end() :].strip() or None
    return vars_found, domain


def _parse_binder_multi(binder: str) -> List[Tuple[List[str], Optional[str]]]:
    """Parse multiple bindings"""
    b = _normalize_ws(binder)
    pieces = _split_top_level_commas(b)
    out: List[Tuple[List[str], Optional[str]]] = []
    for p in pieces:
        vars_found, domain = _parse_binding_piece(p)
        if vars_found or domain is not None:
            out.append((vars_found, domain))
    if not out and b:
        out.append(_parse_binding_piece(b))
    return out


def _canonicalize_domain_expr(s: str) -> str:
    """Normalize domain expression"""
    t = _normalize_ws(s)
    t = re.sub(r"\[([A-Za-z_][A-Za-z0-9_]*)\]", "[idx]", t)
    t = re.sub(r"\[_\d+\]", "[idx]", t)
    return t


def _canonicalize_quantifier_template_vars(template: str) -> str:
    """Normalize quantifier template variables"""
    t = _normalize_ws(template)
    m = _Q_TEMPLATE_RE.match(t)
    if not m:
        return t

    q = m.group(1)
    binder = m.group(2).strip()
    pieces = _split_top_level_commas(binder)

    v_counter = 1
    canon_pieces: List[str] = []

    for piece in pieces:
        vars_found, domain = _parse_binding_piece(piece)
        repl_vars = [f"v{v_counter + i}" for i in range(len(vars_found))]
        v_counter += len(vars_found)

        if domain is None:
            canon_pieces.append(
                ",".join(repl_vars) if repl_vars else _normalize_ws(piece)
            )
        else:
            lhs = ",".join(repl_vars) if repl_vars else _normalize_ws(piece)
            canon_pieces.append(f"{lhs} \\in {_canonicalize_domain_expr(domain)}")

    return f"{q} {', '.join(canon_pieces)} :"


def _dedupe_quantifier_templates_ignore_varnames(templates: List[str]) -> List[str]:
    """Deduplicate quantifier templates, ignoring variable names"""
    out: List[str] = []
    seen: set[str] = set()

    for tmpl in templates or []:
        canon = _canonicalize_quantifier_template_vars(tmpl)
        if canon in seen:
            continue
        seen.add(canon)
        out.append(tmpl)

    return out


def extract_quantifiers_from_text(text: str) -> List[QuantifierHit]:
    """Extract quantifiers from text (supports multi-line)."""
    hits: List[QuantifierHit] = []

    lines = (text or "").splitlines()
    cleaned_lines = [_strip_tla_comment(line) for line in lines]
    cleaned_text = "\n".join(cleaned_lines)

    for m in _Q_RE.finditer(cleaned_text):
        q = m.group(1)
        start_idx = m.start()
        after_q_idx = m.end()

        binder_raw, end_idx = _read_balanced_until_colon(cleaned_text, after_q_idx)

        if (
            end_idx > after_q_idx
            and end_idx <= len(cleaned_text)
            and cleaned_text[end_idx - 1] == ":"
        ):
            bindings = _parse_binder_multi(binder_raw)
            if not bindings:
                continue

            domain_first: Optional[str] = None

            for _, dom in bindings:
                if domain_first is None and dom is not None:
                    domain_first = dom

            pre_text = cleaned_text[:start_idx]
            line_no = pre_text.count("\n") + 1
            last_nl = pre_text.rfind("\n")
            col = start_idx - last_nl

            hits.append(
                QuantifierHit(
                    line=line_no,
                    col=col,
                    quantifier=q,
                    binder_raw=binder_raw.strip(),
                    domain=domain_first,
                )
            )

    return hits


def build_quantifier_templates(spec_content: str) -> List[str]:
    """Build quantifier templates"""
    hits = extract_quantifiers_from_text(spec_content or "")
    templates: List[str] = []
    seen: set[str] = set()

    for h in hits:
        binder = _normalize_ws(h.binder_raw)
        if not binder:
            continue
        key = f"{h.quantifier} {binder} :"
        if key not in seen:
            seen.add(key)
            templates.append(key)

    return _dedupe_quantifier_templates_ignore_varnames(templates)


def build_prompt_from_trace(
    *,
    bad_state_print: str,
    spec_content: str,
    quantifier_templates: List[str],
    existing_clauses: List[str],
    known_true_clauses: List[str],
    known_false_clauses: List[str],
    known_false_counterexamples: Optional[Dict[str, str]] = None,
) -> str:
    """Build prompt from trace to generate complete invariant clauses."""
    spec_part = f"\n{spec_content}\n" if spec_content else ""
    qt_part = "\n".join(quantifier_templates or [])
    existing_part = "\n".join(f"- {clause}" for clause in existing_clauses[:20])
    existing_overflow = (
        f"- ... (and {len(existing_clauses) - 20} more existing clauses)"
        if len(existing_clauses) > 20
        else ""
    )
    known_true_part = "\n".join(f"- {clause}" for clause in known_true_clauses[:20])
    known_true_overflow = (
        f"- ... (and {len(known_true_clauses) - 20} more known-true clauses)"
        if len(known_true_clauses) > 20
        else ""
    )
    known_false_counterexamples = known_false_counterexamples or {}
    known_false_lines: List[str] = []
    for clause in known_false_clauses[:20]:
        known_false_lines.append(f"- {clause}")
        counterexample = _normalize_ws(known_false_counterexamples.get(clause, ""))
        if counterexample:
            known_false_lines.append(f"  Counterexample: {counterexample}")
    known_false_part = "\n".join(known_false_lines)
    known_false_overflow = (
        f"- ... (and {len(known_false_clauses) - 20} more known-false clauses)"
        if len(known_false_clauses) > 20
        else ""
    )

    return f"""
Generate TLA+ inductive invariant clauses that exclude the counterexample states while capturing structural relationships in the specification.

## Requirements
- Complete, self-contained TLA+ expressions with no primed variables or temporal operators
- Use nested quantifiers for dependent domains: \\A x \\in S : \\A y \\in f[x] :
- Generalize from counterexamples instead of hardcoding concrete values or states
- Prefer structural clauses that cover many reachable states, not witness-specific exclusions
- Use only identifiers, operators, and field names already present in the specification or counterexamples
- Do not invent helper operators, fresh constants, or history variables
- Do not repeat or paraphrase existing clauses
- Do not return any clause listed under Known False on Finite Reachable States
- Use Known True on Finite Reachable States only as structural guidance, not as clauses to copy verbatim
- Do not return clauses that literally negate one concrete state or a list of concrete states
- Each Known False entry comes with a violating reachable-state counterexample; treat the post-state as the main violating state and use the pre-state only as auxiliary reachability context when present
- Try loosening the clause by folding that violating reachable state into the clause's quantified or value space to obtain a broader structural candidate
- Try strengthening Known True clauses into tighter structural clauses that still generalize beyond the observed reachable states

## Output Format
Return ONLY a JSON array with **10-15 diverse candidate clauses**:
```json
[{{"clause_name": "name", "clause": "TLA+ expression"}}]
```
- Generate multiple clauses covering different structural relationships
- Include both strong and weaker variants to maximize coverage
- Each clause should capture a distinct aspect of the specification
- Return `[]` only if absolutely no useful clause is available.

## Specification
{spec_part}

## Counterexample States (generalize, don't negate literally)
{bad_state_print}

## Quantifier Templates
{qt_part}

## Existing Clauses (do not repeat)
{existing_part}
{existing_overflow}

## Known True on Finite Reachable States (newest reachable-check results first)
{known_true_part}
{known_true_overflow}

## Known False on Finite Reachable States (newest reachable-check results first)
Each entry comes with one violating reachable-state counterexample, with POST as the main violating state and PRE as auxiliary reachability context when present.
{known_false_part}
{known_false_overflow}
""".strip()


def _call_llm(model_name: Optional[str], prompt: str) -> Optional[str]:
    """Call LLM and return the response text."""
    state = _llm_execution_log_state
    if state is not None and state.mode == "replay":
        return _replay_llm_completion(prompt)

    if os.getenv("I3DP_LLM_PROVIDER", "").strip().lower() == "claude-code":
        if model_name in (None, "anthropic/claude-opus-4.6"):
            model_name = "claude-opus-4-6"
        response = _request_claude_code_completion(model_name, prompt)
        _record_llm_completion(model_name, prompt, response)
        return response

    if model_name:
        resolved_model, client = _resolve_model(model_name)
        if client is None or resolved_model is None:
            return None
        try:
            text = _request_llm_completion(client, resolved_model, prompt)
            if text is not None:
                _record_llm_completion(resolved_model, prompt, text)
            return text
        except Exception as e:
            if isinstance(e, LLMExecutionLogError):
                raise
            logging.error("LLM API error for model %s: %s", resolved_model, e)
            return None

    auto_models = _resolve_auto_models()
    if not auto_models:
        logging.error("No LLM API key found. Set OPENROUTER_API_KEY.")
        return None

    for index, (resolved_model, client) in enumerate(auto_models):
        if index == 0:
            logging.info("Auto-selected model: %s", resolved_model)
        else:
            logging.warning("Falling back to model: %s", resolved_model)
        try:
            text = _request_llm_completion(client, resolved_model, prompt)
        except Exception as e:
            if isinstance(e, LLMExecutionLogError):
                raise
            logging.error("LLM API error for model %s: %s", resolved_model, e)
            continue
        if text is not None:
            _record_llm_completion(resolved_model, prompt, text)
            return text
        logging.error(
            "Model %s returned no text; trying next provider.", resolved_model
        )

    logging.error("All auto-selected LLM providers failed.")
    return None


def _request_claude_code_completion(model: str, prompt: str) -> str:
    """Run an independent Claude Code session and extract its response text.

    I3DP_CLAUDE_EFFORT sets the session's effort level (low, medium, high, xhigh, max).
    I3DP_CLAUDE_TIMEOUT is the per-request limit in seconds (default 1800).
    I3DP_CLAUDE_USAGE_LOG, when set, receives one JSON line per request with its cost and usage.
    """
    effort = os.getenv("I3DP_CLAUDE_EFFORT", "").strip() or None
    timeout = float(os.getenv("I3DP_CLAUDE_TIMEOUT", "1800"))
    env = os.environ.copy()
    # Let Claude Code use its subscription login instead of inherited API settings.
    for name in (
        "ANTHROPIC_API_KEY",
        "ANTHROPIC_AUTH_TOKEN",
        "ANTHROPIC_BASE_URL",
        "ANTHROPIC_PROFILE",
        "CLAUDE_CODE_USE_BEDROCK",
        "CLAUDE_CODE_USE_FOUNDRY",
        "CLAUDE_CODE_USE_VERTEX",
    ):
        env.pop(name, None)
    try:
        completed = subprocess.run(
            [
                "claude",
                "--print",
                "--safe-mode",
                "--setting-sources",
                "",
                "--strict-mcp-config",
                "--tools",
                "",
                "--no-session-persistence",
                "--system-prompt",
                "Follow the instructions in the user message.",
                "--output-format",
                "json",
                "--model",
                model,
                *(["--effort", effort] if effort else []),
            ],
            input=prompt,
            capture_output=True,
            encoding="utf-8",
            timeout=timeout,
            env=env,
        )
    except FileNotFoundError as error:
        raise ClaudeCodeError(
            "Claude Code executable 'claude' was not found on PATH."
        ) from error
    except subprocess.TimeoutExpired as error:
        raise ClaudeCodeError(
            f"Claude Code did not respond within {timeout:g} seconds."
        ) from error
    except (OSError, UnicodeError) as error:
        raise ClaudeCodeError(f"Could not run Claude Code: {error}") from error

    try:
        payload = json.loads(completed.stdout)
    except json.JSONDecodeError:
        payload = None
    result = payload.get("result") if isinstance(payload, dict) else None
    if completed.returncode != 0 or (
        isinstance(payload, dict) and payload.get("is_error")
    ):
        detail = result or completed.stderr.strip() or completed.stdout.strip()
        raise ClaudeCodeError(
            f"Claude Code request failed: {detail or completed.returncode}"
        )
    _log_claude_code_usage(model, effort, payload)
    if not isinstance(result, str) or not result.strip():
        raise ClaudeCodeError("Claude Code returned no completion text.")
    return result


def _log_claude_code_usage(model: str, effort: Optional[str], payload: Any) -> None:
    """Append one request's cost and token usage to I3DP_CLAUDE_USAGE_LOG."""
    path = os.getenv("I3DP_CLAUDE_USAGE_LOG", "").strip()
    if not path or not isinstance(payload, dict):
        return
    record = {
        "time": datetime.now(timezone.utc).isoformat(),
        "model": model,
        "effort": effort,
        "total_cost_usd": payload.get("total_cost_usd"),
        "duration_ms": payload.get("duration_ms"),
        "usage": payload.get("usage"),
        "is_error": payload.get("is_error"),
    }
    with open(path, "a", encoding="utf-8") as handle:
        handle.write(json.dumps(record) + "\n")


def _request_llm_completion(
    client: Any, resolved_model: str, prompt: str
) -> Optional[str]:
    """Send a chat completion request and normalize the response."""
    response = client.chat.completions.create(
        model=resolved_model,
        messages=[{"role": "user", "content": prompt}],
        timeout=120.0,
    )
    text = _response_to_text(response)
    if text is None:
        logging.error(
            "LLM API returned unrecognized response type for model %s: %s",
            resolved_model,
            type(response).__name__,
        )
        return None
    if not text.strip():
        logging.warning("LLM API returned empty text for model %s.", resolved_model)
        return None
    return text


# Provider config:
# (
#   provider name,
#   env var for API key,
#   base URL (or env var name when use_x_api is True),
#   env var for default model override,
#   default model,
#   whether to send x-api-key header
# )
_PROVIDERS = [
    (
        "openrouter",
        "OPENROUTER_API_KEY",
        "https://openrouter.ai/api/v1",
        "OPENROUTER_DEFAULT_MODEL",
        "anthropic/claude-opus-4.6",
        False,
    ),
]


def _build_openai_client(
    *, api_key: str, base_url: Optional[str], default_headers: Dict[str, str]
) -> Optional[Any]:
    if OpenAI is None:
        logging.error("The 'openai' Python package is required for LLM access.")
        return None
    return OpenAI(api_key=api_key, base_url=base_url, default_headers=default_headers)


_PROVIDER_BY_NAME = {provider[0]: provider for provider in _PROVIDERS}

# Model prefix -> provider name in _PROVIDERS
_PREFIX_TO_PROVIDER = {
    "gpt": "openrouter",
    "openai": "openrouter",
    "claude": "openrouter",
    "anthropic": "openrouter",
    "gemini": "openrouter",
    "google": "openrouter",
    "deepseek": "openrouter",
}


def _provider_priority() -> List[Tuple[str, str, str, str, str, bool]]:
    """Return provider order, optionally forcing one provider to highest priority."""
    forced_provider = (os.getenv("I3DP_LLM_PROVIDER") or "").strip().lower()
    if not forced_provider:
        return list(_PROVIDERS)
    if forced_provider not in _PROVIDER_BY_NAME:
        logging.warning(
            "Unknown I3DP_LLM_PROVIDER=%s, using default provider order.",
            forced_provider,
        )
        return list(_PROVIDERS)
    return [provider for provider in _PROVIDERS if provider[0] == forced_provider] + [
        provider for provider in _PROVIDERS if provider[0] != forced_provider
    ]


def _resolve_auto_models() -> List[Tuple[str, Any]]:
    """Resolve all auto-selected model candidates in provider priority order."""
    auto_models = []
    for (
        _provider_name,
        env_key,
        url_or_env,
        model_env_key,
        default_model,
        use_x_api,
    ) in _provider_priority():
        api_key = os.getenv(env_key)
        if not api_key:
            continue
        base_url = os.getenv(url_or_env) if use_x_api else url_or_env
        if use_x_api and not base_url:
            continue
        headers = {"x-api-key": api_key} if use_x_api else {}
        client = _build_openai_client(
            api_key=api_key,
            base_url=base_url,
            default_headers=headers,
        )
        if client is None:
            continue
        resolved_default_model = os.getenv(model_env_key, default_model)
        auto_models.append((resolved_default_model, client))
    return auto_models


def _resolve_model(model_name: Optional[str]) -> Tuple[Optional[str], Optional[Any]]:
    """Resolve model name to (model, client).

    If model_name is given, route by prefix.
    If model_name is None, auto-select by first available API key.
    """
    if model_name:
        model_lower = model_name.lower()
        for prefix, provider_name in _PREFIX_TO_PROVIDER.items():
            if model_lower.startswith(prefix):
                (
                    _name,
                    env_key,
                    url_or_env,
                    _model_env_key,
                    _default_model,
                    use_x_api,
                ) = _PROVIDER_BY_NAME[provider_name]
                api_key = os.getenv(env_key)
                if not api_key:
                    logging.error("Model %s requires %s.", model_name, env_key)
                    return None, None
                base_url = os.getenv(url_or_env) if use_x_api else url_or_env
                if not base_url:
                    logging.error(
                        "%s must be set for model %s.", url_or_env, model_name
                    )
                    return None, None
                headers = {"x-api-key": api_key} if use_x_api else {}
                client = _build_openai_client(
                    api_key=api_key,
                    base_url=base_url,
                    default_headers=headers,
                )
                if client is None:
                    return None, None
                return model_name, client
        logging.error("Unknown model prefix for %s.", model_name)
        return None, None

    # Auto-select: pick first provider with a valid API key
    auto_models = _resolve_auto_models()
    if auto_models:
        default_model, client = auto_models[0]
        logging.info("Auto-selected model: %s", default_model)
        return default_model, client

    logging.error("No LLM API key found. Set OPENROUTER_API_KEY.")
    return None, None


def generate_predicates_with_llm(
    spec_name: str,
    base_dir: str,
    model_name: Optional[str],
    spec_content: str,
    existing_preds: Optional[List[str]] = None,
) -> List[Dict[str, Any]]:
    """Backward-compatible wrapper for older predicate-generation callers."""
    llm_dir = os.path.join(base_dir, "ic3-out", "llm")
    _safe_mkdir(llm_dir)

    existing_preds = existing_preds or []
    existing_part = "\n".join(f"  - {pred}" for pred in existing_preds)
    prompt = f"""
Generate TLA+ state predicates for the specification.

## Specification
{spec_content}

## Existing Predicates
{existing_part}
""".strip()

    central_log = os.path.join(llm_dir, "llm_prompts.log")
    record_llm_prompt(prompt, log_path=central_log)

    text = _call_llm(model_name, prompt)
    if text is None:
        return []

    record_llm_prompt(text, log_path=central_log)
    return parse_invariants_from_llm(text)


def generate_separator_with_llm(
    spec_name: str,
    base_dir: str,
    model_name: str,
    bad_state_print: str,
    existing_clauses: Optional[List[str]] = None,
    known_true_clauses: Optional[List[str]] = None,
    known_false_clauses: Optional[List[str]] = None,
    known_false_counterexamples: Optional[Dict[str, str]] = None,
) -> List[Dict[str, Any]]:
    """Use [github.com](https://github.com/openai/openai-python) OpenAI LLM to generate separators."""
    llm_dir = os.path.join(base_dir, "ic3-out", "llm")
    _safe_mkdir(llm_dir)

    spec_path = os.path.join(base_dir, f"{spec_name}.tla")
    try:
        with open(spec_path, "r") as f:
            spec_content = f.read()
    except Exception as e:
        logging.warning(f"Could not read spec file {spec_path}: {e}")
        spec_content = ""

    quantifier_templates = build_quantifier_templates(spec_content)

    prompt = build_prompt_from_trace(
        bad_state_print=bad_state_print,
        spec_content=spec_content,
        quantifier_templates=quantifier_templates,
        existing_clauses=existing_clauses or [],
        known_true_clauses=known_true_clauses or [],
        known_false_clauses=known_false_clauses or [],
        known_false_counterexamples=known_false_counterexamples or {},
    )

    central_log = os.path.join(llm_dir, "llm_prompts.log")
    record_llm_prompt(prompt, log_path=central_log)

    text = _call_llm(model_name, prompt)
    if text is None:
        return []

    record_llm_prompt(text, log_path=central_log)

    invs = parse_invariants_from_llm(text)
    _check_llm_clause_count_or_die(text, invs)
    return invs
