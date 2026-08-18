import hashlib
import random
import logging
import sys
import os
import time
import subprocess
import re
import json
import platform
import shutil
import tempfile
import textwrap
import unicodedata
from collections import defaultdict
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
from datetime import datetime
from pathlib import Path
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

from .apalache_wrapper import (
    ApalacheError,
    extract_set_as_fun_helpers,
    render_set_as_fun_helper_defs,
    run_apalache_check,
    run_apalache_query,
)
from .utils import CTI, greplines
from .tlc_wrapper import (
    build_tlc_command,
    runtlc,
    runtlc_check_violated_invariants,
    TLCError,
    get_tlc_output_capture_path,
    _has_completion_marker,
    _read_tlc_output,
    classify_tlc_outcome,
    log_tlc_command,
    log_tlc_output_lines,
    _run_tlc_subprocess_with_dfid_fallback,
)
from .tla_gen import generate_invs_with_llm
from .llm_interface import LLMReplayExhaustedError
from .config import get_config
from .tlc_pool import TLCProcessPool

DEFAULT_IC3_QUERY_TRACE_BUDGET = 256
DEFAULT_PROMPT_CTI_LIMIT = 5
_STRCONJ_NAME_RE = re.compile(r"^StrConj_(\d+)$")


@dataclass(frozen=True)
class IC3Frame:
    """One explicit IC3 frame."""

    level: int
    clauses: Tuple[str, ...]


@dataclass(frozen=True)
class ProofObligation:
    """One proof obligation rooted at a predecessor cube."""

    frame_level: int
    pre_state: str
    post_state: str
    action_name: Optional[str]
    parent_id: Optional[str]
    origin: str = "frontier"
    diversification_pre_states: Tuple[str, ...] = ()
    predecessor_checked: bool = False

    @property
    def level(self) -> int:
        return self.frame_level


@dataclass(frozen=True)
class CandidateScore:
    """A validated candidate clause together with the CTIs it blocks."""

    clause: str
    covered_cti_ids: frozenset[str]
    source: str = "llm"


class FiniteReachableClauseConflictError(RuntimeError):
    """Raised when one clause is labeled both true and false on finite reachables."""


@dataclass
class FiniteReachableClauseMemory:
    """Track clause truth labels from finite reachable-state checks within one run."""

    true_clauses: Set[str] = field(default_factory=set)
    false_clauses: Set[str] = field(default_factory=set)
    recent_true_clauses: Tuple[str, ...] = ()
    recent_false_clauses: Tuple[str, ...] = ()
    false_clause_counterexamples: Dict[str, str] = field(default_factory=dict)

    def record_true(self, clauses: Sequence[str]) -> None:
        self.true_clauses.update(
            clause for clause in clauses if clause not in self.false_clauses
        )

    def record_false(
        self,
        clauses: Sequence[str],
        counterexamples: Optional[Dict[str, str]] = None,
    ) -> None:
        self.true_clauses.difference_update(clauses)
        self.false_clauses.update(clauses)
        for clause, counterexample in (counterexamples or {}).items():
            if clause in self.false_clauses and counterexample:
                self.false_clause_counterexamples[clause] = counterexample




@dataclass(frozen=True)
class ObligationTriggerState:
    """Aggregated history for deciding when predecessor blocking is worthwhile."""

    attempts: int
    family_attempts: int


class StatusBox:
    """Persistent status box showing selected invariants at the top of terminal."""

    def __init__(self, mode: str = "auto"):
        self.conjuncts = []
        self.round_ctis_eliminated = 0
        self.current_round = 0
        self.current_iter = 0
        self.remaining_ctis = 0
        self.conjuncts_at_round_start = 0
        self.cumulative_ctis_eliminated = 0
        self.cumulative_total_ctis = 0
        self.stage = "startup"
        self.frame_count = 0
        self.frame_clause_counts = []
        self.active_frame_clause_count = 0
        self.display_frame_level = None
        self.output_frame_level = None
        self.admitted_clauses = 0
        self.push_successes = 0
        self.push_failures = 0
        self.relative_checks = 0
        self.max_visible_conjuncts = 6
        self._stream = self._select_stream(mode)
        self._last_emitted_snapshot: Optional[Dict[str, Any]] = None

    @staticmethod
    def _select_stream(mode: str):
        if mode == "on":
            return sys.stdout
        if mode == "off":
            return None
        for stream in (sys.stdout, sys.stderr):
            if bool(getattr(stream, "isatty", lambda: False)()):
                return stream
        return None

    @staticmethod
    def _display_width(text):
        """Return terminal display width for a string."""
        width = 0
        for ch in text:
            if unicodedata.combining(ch):
                continue
            width += 2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1
        return width

    @classmethod
    def _pad_to_width(cls, text, width):
        """Pad text with spaces to exactly match display width."""
        pad = width - cls._display_width(text)
        if pad <= 0:
            return text
        return text + (" " * pad)

    @classmethod
    def _split_oversized_token(cls, token: str, width: int) -> List[str]:
        """Split one oversized token into display-width-constrained chunks."""
        if width <= 0:
            return [token]

        pieces: List[str] = []
        current: List[str] = []
        current_width = 0
        for ch in token:
            ch_width = (
                0
                if unicodedata.combining(ch)
                else (2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1)
            )
            if current and current_width + ch_width > width:
                pieces.append("".join(current))
                current = [ch]
                current_width = ch_width
                continue
            current.append(ch)
            current_width += ch_width
        if current:
            pieces.append("".join(current))
        return pieces or [token]

    @classmethod
    def _wrap_to_width(cls, text, width):
        """Wrap text to fit display width without breaking readable tokens when possible."""
        if width <= 0:
            return [""]
        wrapped_lines: List[str] = []
        token_re = re.compile(r"(\s+|/\\|\\\/|=>|<=>|<=>|, )")

        for paragraph in text.split("\n"):
            tokens = [token for token in token_re.split(paragraph) if token]
            if not tokens:
                wrapped_lines.append("")
                continue

            current = ""
            for token in tokens:
                candidate = current + token
                if cls._display_width(candidate) <= width:
                    current = candidate
                    continue

                if current.strip():
                    wrapped_lines.append(current.rstrip())
                    current = token.lstrip()
                else:
                    current = token.lstrip()

                if cls._display_width(current) > width:
                    oversized_parts = cls._split_oversized_token(current, width)
                    wrapped_lines.extend(oversized_parts[:-1])
                    current = oversized_parts[-1]

            wrapped_lines.append(current.rstrip())

        return wrapped_lines

    def _box_width(self) -> int:
        """Return a readable content width based on the active output stream."""
        default_width = 78
        if self._stream is None:
            return default_width
        columns = shutil.get_terminal_size(fallback=(default_width + 2, 24)).columns
        return max(60, min(columns - 2, 110))

    @classmethod
    def _append_wrapped_line(cls, lines: List[str], text: str, width: int) -> None:
        for wrapped in cls._wrap_to_width(text, width):
            lines.append(f"│{cls._pad_to_width(wrapped, width)}│")

    @staticmethod
    def _format_stage_label(stage: str) -> str:
        if not stage:
            return "Idle"
        return stage.replace("_", " ").replace("-", " ").strip().title() or "Idle"

    @staticmethod
    def _format_frame_ref(level: Optional[int]) -> str:
        if level is None:
            return "pending"
        return f"F{level}"

    def _active_frame_summary(self) -> str:
        if not self.frame_clause_counts:
            return "pending"
        if self.current_round <= 0:
            return "F0 (init)"
        clause_word = "clause" if self.active_frame_clause_count == 1 else "clauses"
        return (
            f"F{self.current_round} "
            f"({self.active_frame_clause_count} {clause_word})"
        )

    def _frame_snapshot(self) -> str:
        if not self.frame_clause_counts:
            return "not initialized"
        tokens = []
        for level, clause_count in self.frame_clause_counts:
            if level == 0:
                token = "F0:init"
            else:
                token = f"F{level}:Safety /\\ {clause_count}c"
            if self.output_frame_level is not None and level == self.output_frame_level:
                token += "*"
            tokens.append(token)
        return ", ".join(tokens)

    def _visible_conjuncts(self) -> List[Tuple[str, str]]:
        visible = []
        for index, item in enumerate(self.conjuncts[: self.max_visible_conjuncts]):
            if isinstance(item, (tuple, list)) and len(item) >= 2:
                visible.append((str(item[0]), str(item[1])))
            else:
                visible.append((f"Conj_{index}", str(item)))
        return visible

    def _snapshot_state(self) -> Dict[str, Any]:
        return {
            "stage": self.stage,
            "current_round": self.current_round,
            "frame_count": self.frame_count,
            "frame_clause_counts": tuple(self.frame_clause_counts),
            "active_frame_clause_count": self.active_frame_clause_count,
            "display_frame_level": self.display_frame_level,
            "output_frame_level": self.output_frame_level,
            "admitted_clauses": self.admitted_clauses,
            "push_successes": self.push_successes,
            "push_failures": self.push_failures,
            "visible_conjuncts": tuple(self._visible_conjuncts()),
            "conjunct_count": len(self.conjuncts),
        }

    def _should_emit_snapshot(self, snapshot: Dict[str, Any]) -> bool:
        if snapshot["admitted_clauses"] <= 0 and snapshot["push_successes"] <= 0:
            return False
        if self._last_emitted_snapshot is None:
            return True
        if snapshot["admitted_clauses"] > self._last_emitted_snapshot["admitted_clauses"]:
            return True
        return snapshot["push_successes"] > self._last_emitted_snapshot["push_successes"]

    def _derive_update_reason(self, snapshot: Dict[str, Any]) -> str:
        previous = self._last_emitted_snapshot
        if previous is None:
            return "clause added"
        if snapshot["push_successes"] > previous["push_successes"]:
            return "frame changed"
        return "clause added"

    def _status_header(self, reason: str) -> str:
        return (
            f"[status] {reason} | stage={self._format_stage_label(self.stage)} | "
            f"active={self._active_frame_summary()} | snapshot={self._frame_snapshot()}"
        )

    def _get_box_content(self) -> str:
        """Generate the current box content."""
        lines = []
        width = self._box_width()
        visible_conjuncts = self.conjuncts[: self.max_visible_conjuncts]
        left = " IC3 STATUS"
        right = f"Stage: {self._format_stage_label(self.stage)}"
        pad = width - self._display_width(left) - self._display_width(right)
        lines.append("┌" + "─" * width + "┐")
        if pad > 0:
            lines.append(f"│{left}{' ' * pad}{right}│")
        else:
            self._append_wrapped_line(lines, f"{left} {right}", width)
        lines.append("├" + "─" * width + "┤")
        self._append_wrapped_line(
            lines,
            " Active frame: "
            f"{self._active_frame_summary()} | Clause view: "
            f"{self._format_frame_ref(self.display_frame_level)} | Output frame: "
            f"{self._format_frame_ref(self.output_frame_level)}",
            width,
        )
        self._append_wrapped_line(
            lines,
            " Obligations: "
            f"open {self.remaining_ctis} | solved {self.current_iter}",
            width,
        )
        self._append_wrapped_line(
            lines,
            " Blocked: "
            f"{self.cumulative_ctis_eliminated}/{self.cumulative_total_ctis} | "
            f"Clauses: showing {len(visible_conjuncts)}/{len(self.conjuncts)} | "
            f"admitted {self.admitted_clauses}",
            width,
        )
        self._append_wrapped_line(
            lines,
            " Push: "
            f"{self.push_successes} ok / {self.push_failures} failed | "
            f"Relative checks: {self.relative_checks} | Total frames: "
            f"{self.frame_count}",
            width,
        )
        self._append_wrapped_line(
            lines,
            f" Snapshot: {self._frame_snapshot()}",
            width,
        )
        lines.append("├" + "─" * width + "┤")
        self._append_wrapped_line(
            lines,
            f" Visible Clauses ({len(visible_conjuncts)}/{len(self.conjuncts)})",
            width,
        )
        lines.append("├" + "─" * width + "┤")

        if not self.conjuncts:
            lines.append("│" + " " * width + "│")
            empty_msg = " No invariants selected yet"
            left_pad = max((width - self._display_width(empty_msg)) // 2, 0)
            msg_line = (" " * left_pad) + empty_msg
            lines.append("│" + self._pad_to_width(msg_line, width) + "│")
            lines.append("│" + " " * width + "│")
        else:
            for i, item in enumerate(visible_conjuncts):
                if isinstance(item, (tuple, list)) and len(item) >= 2:
                    name, expr = item[0], item[1]
                else:
                    name = f"Conj_{i}"
                    expr = str(item)
                prefix = f" {name}: "
                content_len = width - self._display_width(prefix)
                wrapped_expr = self._wrap_to_width(expr, content_len)
                continuation_prefix = " " * self._display_width(prefix)
                for line_index, expr_line in enumerate(wrapped_expr):
                    line_prefix = prefix if line_index == 0 else continuation_prefix
                    line_content = line_prefix + expr_line
                    lines.append(f"│{self._pad_to_width(line_content, width)}│")
            hidden_count = len(self.conjuncts) - len(visible_conjuncts)
            if hidden_count > 0:
                lines.append("├" + "─" * width + "┤")
                self._append_wrapped_line(
                    lines,
                    f" ... {hidden_count} more clauses hidden to keep the box readable.",
                    width,
                )
        lines.append("└" + "─" * width + "┘")

        return "\n".join(lines)

    def update(
        self,
        conjuncts=None,
        round_ctis_eliminated=None,
        current_round=None,
        current_iter=None,
        remaining_ctis=None,
        conjuncts_at_round_start=None,
        cumulative_ctis_eliminated=None,
        cumulative_total_ctis=None,
        stage=None,
        frame_count=None,
        frame_clause_counts=None,
        active_frame_clause_count=None,
        display_frame_level=None,
        output_frame_level=None,
        admitted_clauses=None,
        push_successes=None,
        push_failures=None,
        relative_checks=None,
        event_reason: Optional[str] = None,
        emit_snapshot: bool = True,
    ):
        """Update the status box with new information."""
        if conjuncts is not None:
            self.conjuncts = conjuncts
        if round_ctis_eliminated is not None:
            self.round_ctis_eliminated = round_ctis_eliminated
        if current_round is not None:
            self.current_round = current_round
        if current_iter is not None:
            self.current_iter = current_iter
        if remaining_ctis is not None:
            self.remaining_ctis = remaining_ctis
        if conjuncts_at_round_start is not None:
            self.conjuncts_at_round_start = conjuncts_at_round_start
        if cumulative_ctis_eliminated is not None:
            self.cumulative_ctis_eliminated = cumulative_ctis_eliminated
        if cumulative_total_ctis is not None:
            self.cumulative_total_ctis = cumulative_total_ctis
        if stage is not None:
            self.stage = stage
        if frame_count is not None:
            self.frame_count = frame_count
        if frame_clause_counts is not None:
            self.frame_clause_counts = frame_clause_counts
        if active_frame_clause_count is not None:
            self.active_frame_clause_count = active_frame_clause_count
        if display_frame_level is not None:
            self.display_frame_level = display_frame_level
        if output_frame_level is not None:
            self.output_frame_level = output_frame_level
        if admitted_clauses is not None:
            self.admitted_clauses = admitted_clauses
        if push_successes is not None:
            self.push_successes = push_successes
        if push_failures is not None:
            self.push_failures = push_failures
        if relative_checks is not None:
            self.relative_checks = relative_checks

        if self._stream is None or not emit_snapshot:
            return
        snapshot = self._snapshot_state()
        if not self._should_emit_snapshot(snapshot):
            return
        reason = event_reason or self._derive_update_reason(snapshot)
        content = self._get_box_content()
        self._stream.write("\n" + self._status_header(reason) + "\n" + content + "\n")
        self._stream.flush()
        self._last_emitted_snapshot = snapshot


def _is_metadir_collision(stderr_text: str) -> bool:
    lowered = stderr_text.lower()
    return "directory already exists" in lowered or (
        "writes its files to a directory whose name is generated from the current time"
        in lowered
        and "trying to run tlc again will probably fix this problem" in lowered
    )


class InductiveInvGen:
    """
    Encapsulates the algorithm for inferring an inductive invariant given a
    protocol specification, safety property, and various other parameters.
    """

    def __init__(
        self,
        specdir=None,
        specname=None,
        safety="Safety",
        constants="",
        state_constraint="",
        quant_inv="",
        model_consts="",
        symmetry=False,
        simulate=False,
        simulate_depth=6,
        typeok="TypeOK",
        seed=0,
        num_simulate_traces=50000,
        ic3_query_trace_budget=None,
        tlc_workers=12,
        java_exe="java",
        llm_model_name=None,
        status_ui="auto",
        adaptive_exact=False,
        use_apalache=False,
        apalache_heap_gb=None,
        **legacy_kwargs,
    ):
        self._legacy_api_mode = False

        # Backward compatibility for older constructor kwargs used by tests/tools.
        if "base_dir" in legacy_kwargs:
            specdir = legacy_kwargs.pop("base_dir")
            self._legacy_api_mode = True
        if "spec_name" in legacy_kwargs:
            specname = legacy_kwargs.pop("spec_name")
            self._legacy_api_mode = True
        if "model_name" in legacy_kwargs and llm_model_name is None:
            llm_model_name = legacy_kwargs.pop("model_name")

        if legacy_kwargs:
            unknown = ", ".join(sorted(legacy_kwargs.keys()))
            raise TypeError(f"Unexpected keyword arguments: {unknown}")

        if specdir is None:
            specdir = "."
        if specname is None:
            specname = "spec"
        if safety is None:
            safety = "Safety"
        if constants is None:
            constants = ""
        if state_constraint is None:
            state_constraint = ""
        if quant_inv is None:
            quant_inv = ""
        if model_consts is None:
            model_consts = ""

        self.java_exe = java_exe
        self.java_version_info = None

        self._conf = get_config(specdir)
        self.specdir = specdir
        self.results_dirname = self._conf.results_dir_name
        self.specname = specname
        self.safety = safety

        self.llm_model_name = llm_model_name
        self._quant_templates_logged = False

        self.seed = seed
        self.tlc_workers = tlc_workers
        self.effective_tlc_workers = self._resolve_tlc_workers(tlc_workers)

        # Set an upper limit on CTIs per round to avoid TLC getting overwhelmend. Hope is that
        # this will be enough to provide reasonably even sampling of the CTI space.
        self.MAX_NUM_CTIS_PER_ROUND = 10000

        # Adjust the number of traces generated by each worker so that the overall
        # amount is roughly equal to the specified number of traces.
        self.num_simulate_traces = num_simulate_traces
        if ic3_query_trace_budget is None:
            ic3_query_trace_budget = min(
                self.num_simulate_traces, DEFAULT_IC3_QUERY_TRACE_BUDGET
            )

        self.quant_inv = quant_inv

        if isinstance(constants, list):
            constants = "\n".join(constants)
        self.constants = constants

        self.state_constraint = state_constraint
        if isinstance(model_consts, dict):
            names = [
                str(name).strip() for name in model_consts.keys() if str(name).strip()
            ]
            model_consts = f"CONSTANT {','.join(names)}" if names else ""
        elif isinstance(model_consts, list):
            model_consts = "\n".join(
                str(item) for item in model_consts if str(item).strip()
            )
        self.model_consts = model_consts
        self.symmetry = symmetry
        self.simulate = simulate
        self.simulate_depth = simulate_depth
        self.typeok = typeok
        self.simulation_typeok = typeok
        self.exact_typeok = typeok
        self.adaptive_exact = adaptive_exact
        self.use_apalache = use_apalache
        self.apalache_heap_gb = apalache_heap_gb

        self.strengthening_conjuncts = []

        self.all_sat_invs = set()
        self.all_checked_invs = set()
        self._retained_llm_clauses: Set[str] = set()
        self._invalidated_clauses: Set[str] = set()
        self._finite_reachable_clause_memory = FiniteReachableClauseMemory()

        self.is_inductive = False

        random.seed(self.seed)

        self.ctigen_duration_secs = 0
        self.invcheck_duration_secs = 0
        self.ctielimcheck_duration_secs = 0
        self.total_duration_secs = 0
        self.frontier_query_duration_secs = 0
        self.predecessor_query_duration_secs = 0
        self.clause_query_duration_secs = 0
        self.exact_query_duration_secs = 0
        self.llm_call_duration_secs = 0
        self.syntax_filter_duration_secs = 0
        self.invariant_tlc_check_duration_secs = 0
        self.total_num_ctis_eliminated = 0
        self.total_num_cti_elimination_rounds = 0
        self.cumulative_total_ctis = 0
        self.frontier_query_count = 0
        self.predecessor_query_count = 0
        self.clause_query_count = 0
        self.exact_query_count = 0
        self.llm_call_count = 0
        self.adaptive_exact_frontier_hits = 0
        self.adaptive_exact_predecessor_hits = 0
        self.adaptive_exact_clause_hits = 0

        self.global_inv_counter = 0
        self._cti_elim_call_counter = 0
        self.algorithm = "tlc_ic3_hybrid"
        self.frames: List[IC3Frame] = []
        self.blocked_obligations = 0
        self.push_successes = 0
        self.push_failures = 0
        self.admitted_clauses = 0
        self._clause_name_map: Dict[str, str] = {}
        self._clause_query_cache: Dict[
            Tuple[int, Tuple[str, ...], str], Optional[CTI]
        ] = {}
        self._initial_state_expr_cache: Dict[int, bool] = {}
        self._init_cti_cache: Dict[str, Optional[CTI]] = {}
        self._state_tuple_expr_cache: Optional[str] = None
        self._inductive_frame_level: Optional[int] = None
        self.proof_obligations_solved = 0
        self.relative_checks = 0
        self._max_ctis_per_chunk = 256
        self._ic3_query_trace_budget = max(
            1, min(self.num_simulate_traces, ic3_query_trace_budget)
        )
        self._cti_continue_supported = True
        self._query_continue_supported = True
        self._clause_coverage_hits: Dict[str, Set[str]] = {}
        self._clause_coverage_evaluated: Dict[str, Set[str]] = {}
        self._max_push_block_retries = 3
        self._max_obligation_retries = 10
        self._aggregate_llm_rounds_after_frontier_exhaustion = 5
        self._obligation_attempt_counts: Dict[str, int] = {}
        self._obligation_retry_counts: Dict[str, int] = {}
        self._obligation_family_attempt_counts: Dict[
            Tuple[int, Optional[str], Tuple[str, ...]], int
        ] = {}
        self._obligation_family_pre_states: Dict[
            Tuple[int, Optional[str], Tuple[str, ...]], Set[str]
        ] = {}
        self._prompt_cti_display_counts: Dict[Tuple[int, str, str], int] = {}
        self._prompt_cti_known_keys: Set[Tuple[int, str, str]] = set()
        self._frontier_seen_pre_states: Dict[int, Set[str]] = defaultdict(set)
        self._conf.get_gen_tla_dir().mkdir(parents=True, exist_ok=True)

        # Initialize TLC process pool for concurrent execution
        self.tlc_pool: Optional[TLCProcessPool] = None
        self.parallel_queries_enabled = True
        self.tlc_pool_size = 0
        self.status_box = StatusBox(mode=status_ui)
        self._update_status_box(stage="startup")

    @staticmethod
    def _resolve_tlc_workers(tlc_workers: int | str) -> int:
        if tlc_workers == "auto":
            return max(1, os.cpu_count() or 1)
        return max(1, int(tlc_workers))

    def _estimate_spec_complexity(self) -> int:
        """Estimate spec complexity based on state space characteristics.

        Returns:
            Complexity score (0-100):
            - 0-20: Simple (e.g., TwoPhase, Peterson)
            - 21-60: Medium (e.g., Paxos, Raft)
            - 61-100: Complex (e.g., Tendermint, Byzantine Paxos)
        """
        score = 0
        spec_file = Path(self.specdir) / f"{self.specname}.tla"

        if not spec_file.exists():
            logging.warning(
                "Spec file not found for complexity estimation: %s", spec_file
            )
            return 50  # Default to medium complexity

        try:
            spec_content = spec_file.read_text()

            # 1. Count state variables from TypeOK (conjuncts with /\)
            typeok_match = re.search(
                rf"{re.escape(self.typeok)}\s*==\s*(.*?)(?=\n\w+\s*==|\Z)",
                spec_content,
                re.DOTALL,
            )
            if typeok_match:
                typeok_lines = typeok_match.group(1)
                num_vars = len(re.findall(r"/\\", typeok_lines))
                score += min(30, num_vars * 3)

            # 2. Count action branches from Next (disjuncts with \/)
            next_match = re.search(
                r"Next\s*==\s*(.*?)(?=\n\w+\s*==|\Z)", spec_content, re.DOTALL
            )
            if next_match:
                next_lines = next_match.group(1)
                num_actions = len(re.findall(r"\\/", next_lines))
                score += min(30, num_actions * 2)

            # 3. Check Init for existential quantifiers (indicates non-determinism)
            init_match = re.search(
                r"Init\s*==\s*(.*?)(?=\n\w+\s*==|\Z)", spec_content, re.DOTALL
            )
            if init_match:
                init_lines = init_match.group(1)
                has_existential = r"\E" in init_lines or r"\in" in init_lines
                if has_existential:
                    score += 20

            # 4. Parse constants from config for scale estimation
            if self.constants:
                for const_line in self.constants.split("\n"):
                    match = re.search(r"=\s*(\d+)", const_line)
                    if match:
                        value = int(match.group(1))
                        score += min(20, value * 2)

            logging.debug("Spec complexity score: %d", score)
            return min(100, score)

        except Exception as e:
            logging.warning("Failed to estimate spec complexity: %s", e)
            return 50  # Default to medium complexity

    def _adaptive_trace_budget(self, complexity: int) -> int:
        """Map complexity score to trace budget.

        Args:
            complexity: Complexity score from _estimate_spec_complexity()

        Returns:
            Recommended trace budget for IC3 queries.
        """
        if complexity <= 20:
            return 32  # Simple specs
        elif complexity <= 60:
            return 128  # Medium specs (current default)
        else:
            return 512  # Complex specs

    def __del__(self):
        """Cleanup TLC process pool on destruction."""
        if self.tlc_pool is not None:
            self.tlc_pool.shutdown(wait=False)
            self.tlc_pool = None

    def _ensure_tlc_pool(self, sampling_runs: int) -> Optional[TLCProcessPool]:
        if (
            not self.parallel_queries_enabled
            or self.tlc_pool_size <= 0
            or sampling_runs <= 1
        ):
            return None
        if self.tlc_pool is None:
            self.tlc_pool = TLCProcessPool(max_workers=self.tlc_pool_size)
        return self.tlc_pool

    def save_java_version_info(self):
        cmd = [self.java_exe, "-version"]
        proc = subprocess.Popen(cmd, stderr=subprocess.PIPE)
        try:
            out = proc.stderr.read().decode(sys.stderr.encoding)
            self.java_version_info = " ".join(out.splitlines())
        except (OSError, subprocess.SubprocessError) as e:
            logging.debug(f"Failed to get Java version: {e}")
        finally:
            proc.stderr.close()
            proc.wait()

    def get_stats_obj(self):
        now = datetime.now().isoformat()
        output_clause_count = len(self.get_output_conjuncts())
        results_obj = {
            "date": now,
            "algorithm": self.algorithm,
            "is_inductive": self.is_inductive,
            "inv_size": output_clause_count + 1,
            "invcheck_duration_secs": self.invcheck_duration_secs,
            "ctielimcheck_duration_secs": self.ctielimcheck_duration_secs,
            "ctigen_duration_secs": self.ctigen_duration_secs,
            "total_duration_secs": self.total_duration_secs,
            "frontier_query_duration_secs": self.frontier_query_duration_secs,
            "predecessor_query_duration_secs": self.predecessor_query_duration_secs,
            "clause_query_duration_secs": self.clause_query_duration_secs,
            "exact_query_duration_secs": self.exact_query_duration_secs,
            "llm_call_duration_secs": self.llm_call_duration_secs,
            "syntax_filter_duration_secs": self.syntax_filter_duration_secs,
            "invariant_tlc_check_duration_secs": self.invariant_tlc_check_duration_secs,
            "total_num_ctis_eliminated": self.get_total_num_ctis_eliminated(),
            "total_num_cti_elimination_rounds": self.get_total_num_cti_elimination_rounds(),
            "total_num_invs_generated": self.get_total_num_invs_generated(),
            "total_num_invs_checked": self.get_total_num_invs_checked(),
            "opt_quant_minimize": False,
            "tlc_workers": self.tlc_workers,
            "tlc_workers_effective": self.effective_tlc_workers,
            "seed": self.seed,
            "os": os.name,
            "system": platform.system(),
            "java_exe": self.java_exe,
            "java_version_info": self.java_version_info,
            "processor": platform.processor(),
            "cpu_count": os.cpu_count(),
            "frame_count": len(self.frames) - 1 if self.frames else 0,
            "blocked_obligations": self.blocked_obligations,
            "push_successes": self.push_successes,
            "push_failures": self.push_failures,
            "admitted_clauses": self.admitted_clauses,
            "proof_obligations_solved": self.proof_obligations_solved,
            "relative_checks": self.relative_checks,
            "frontier_query_count": self.frontier_query_count,
            "predecessor_query_count": self.predecessor_query_count,
            "clause_query_count": self.clause_query_count,
            "exact_query_count": self.exact_query_count,
            "llm_call_count": self.llm_call_count,
        }
        return results_obj

    def get_results_dir(self):
        return Path(self.specdir) / self.results_dirname

    @contextmanager
    def _timer(self, attr: str):
        start = time.time()
        yield
        setattr(self, attr, getattr(self, attr) + (time.time() - start))

    def get_total_num_ctis_eliminated(self):
        return self.total_num_ctis_eliminated

    def get_total_num_cti_elimination_rounds(self):
        return self.total_num_cti_elimination_rounds

    def get_total_num_invs_generated(self):
        return len(self.all_sat_invs)

    def get_total_num_invs_checked(self):
        return len(self.all_checked_invs)

    @staticmethod
    def _clause_order_key(clause: str) -> Tuple[int, str]:
        return len(clause), clause

    @classmethod
    def _normalize_clauses(cls, clauses: Iterable[str]) -> Tuple[str, ...]:
        return tuple(
            sorted(
                {clause for clause in clauses if clause},
                key=cls._clause_order_key,
            )
        )

    def _record_finite_reachable_clause_results(
        self,
        checked_clauses: Iterable[str],
        true_clauses: Iterable[str],
    ) -> None:
        normalized_checked = self._normalize_clauses(checked_clauses)
        normalized_true = self._normalize_clauses(true_clauses)
        true_clause_set = set(normalized_true)
        normalized_false = tuple(
            clause for clause in normalized_checked if clause not in true_clause_set
        )
        new_false = tuple(
            clause
            for clause in normalized_false
            if clause not in self._finite_reachable_clause_memory.false_clauses
            or clause
            not in self._finite_reachable_clause_memory.false_clause_counterexamples
        )
        false_counterexamples = {
            clause: counterexample
            for clause in new_false
            if (counterexample := self._find_finite_reachable_counterexample(clause))
        }
        self._finite_reachable_clause_memory.recent_true_clauses = normalized_true
        self._finite_reachable_clause_memory.recent_false_clauses = normalized_false
        self._finite_reachable_clause_memory.record_true(normalized_true)
        self._finite_reachable_clause_memory.record_false(
            normalized_false,
            counterexamples=false_counterexamples,
        )
        for clause in normalized_true:
            self._init_cti_cache.setdefault(clause, None)

    def _find_finite_reachable_counterexample(self, clause: str) -> Optional[str]:
        reserved_names = self._reserved_identifier_names()
        expr = self._rename_conflicting_quantifier_vars(clause, reserved_names)
        spec_base_name = (
            f"{self.specname}_InvWitness_{self.seed}_{random.randint(0, 1000000)}"
        )
        module_lines = [
            f"---- MODULE {spec_base_name} ----",
            f"EXTENDS {self.specname}",
            "",
        ]
        if self.model_consts:
            module_lines.extend(self.model_consts.rstrip("\n").splitlines())
            module_lines.append("")
        self._append_operator_expr(module_lines, "Inv0", expr)
        module_lines.extend(["", "===="])

        gen_tla_dir = self._conf.get_gen_tla_dir()
        witness_spec_name = f"{self._conf.gen_tla_dir_name}/{spec_base_name}"
        witness_spec_file = gen_tla_dir / spec_base_name
        witness_tla_file = f"{witness_spec_file}.tla"
        with open(witness_tla_file, "w", encoding="utf-8") as handle:
            handle.write("\n".join(module_lines) + "\n")

        witness_cfg = "INIT Init\n"
        witness_cfg += "NEXT Next\n"
        witness_cfg += self.constants
        witness_cfg += "\n"
        witness_cfg += self.state_constraint
        witness_cfg += "\n"
        if self.symmetry:
            witness_cfg += "SYMMETRY Symmetry\n"
        witness_cfg += "INVARIANT Inv0\n"

        witness_cfg_file = f"{witness_spec_file}.cfg"
        witness_cfg_name = f"{witness_spec_name}.cfg"
        with open(witness_cfg_file, "w", encoding="utf-8") as handle:
            handle.write(witness_cfg)

        workdir = None if self.specdir == "" else self.specdir
        try:
            lines = runtlc(
                witness_spec_name,
                config=witness_cfg_name,
                tlc_workers=self.tlc_workers,
                cwd=workdir,
                java=self.java_exe,
                check_all_invariants=False,
                continue_on_violation=False,
                outcome_mode="invariant_check",
                require_completion=False,
            )
        except TLCError as exc:
            logging.warning(
                "Failed extracting finite-reachable counterexample for clause=%s error=%s",
                clause,
                exc,
            )
            return None

        parsed_ctis = self.parse_ctis(lines)
        if not parsed_ctis:
            return None
        selected_cti = sorted(parsed_ctis)[0]
        if selected_cti.getPostStateString():
            return (
                f"POST: {selected_cti.getPostStateString()}\n"
                f"PRE: {selected_cti.getCTIStateString()}"
            )
        return selected_cti.getCTIStateString()

    def _known_false_counterexamples_for_prompt(
        self, clauses: Sequence[str]
    ) -> Dict[str, str]:
        memory = self._finite_reachable_clause_memory.false_clause_counterexamples
        return {clause: memory[clause] for clause in clauses if clause in memory}

    @classmethod
    def _prioritize_recent_clauses(
        cls,
        recent_clauses: Iterable[str],
        all_clauses: Iterable[str],
        excluded_clauses: Iterable[str] = (),
    ) -> Tuple[str, ...]:
        excluded = set(excluded_clauses)
        ordered_recent = tuple(
            clause
            for clause in cls._normalize_clauses(recent_clauses)
            if clause not in excluded
        )
        recent_set = set(ordered_recent)
        ordered_older = tuple(
            clause
            for clause in cls._normalize_clauses(all_clauses)
            if clause not in excluded and clause not in recent_set
        )
        return ordered_recent + ordered_older

    def _all_named_clauses(self, clauses: Sequence[str]) -> List[Tuple[str, str]]:
        named: List[Tuple[str, str]] = []
        for clause in clauses:
            name = self._clause_name_map.get(clause)
            if name is None:
                name = f"StrConj_{self.global_inv_counter}"
                self.global_inv_counter += 1
                self._clause_name_map[clause] = name
            named.append((name, clause))
        named.sort(key=lambda item: (self._clause_order_key(item[1]), item[0]))
        return named

    def _clause_name(self, clause: str) -> str:
        return self._all_named_clauses([clause])[0][0]

    def _describe_frame_for_clause(self, level: int, clause: str) -> str:
        clauses = self._frame_clauses(level)
        clause_count = len(clauses)
        if clause in clauses:
            clause_index = clauses.index(clause) + 1
            return f"F{level}[{clause_count} clauses; clause {clause_index}/{clause_count}]"
        return f"F{level}[{clause_count} clauses; clause absent]"

    def _format_clause_refs(self, clauses: Sequence[str]) -> str:
        if not clauses:
            return "[]"
        return (
            "["
            + ", ".join(f"{self._clause_name(clause)}={clause}" for clause in clauses)
            + "]"
        )

    def _visible_frame_clauses(self, level: int) -> Tuple[str, ...]:
        return tuple(
            clause for clause in self._frame_clauses(level) if clause != self.safety
        )

    @staticmethod
    def _named_clause_age_key(name: str) -> Tuple[int, str]:
        match = _STRCONJ_NAME_RE.fullmatch(name)
        if match is None:
            return (sys.maxsize, name)
        return (int(match.group(1)), name)

    def _visible_frame_named_clauses_old_to_new(
        self, level: int
    ) -> List[Tuple[str, str]]:
        named: List[Tuple[str, str]] = []
        for clause in self._visible_frame_clauses(level):
            name = self._clause_name_map.get(clause)
            if name is None:
                name = f"StrConj_{self.global_inv_counter}"
                self.global_inv_counter += 1
                self._clause_name_map[clause] = name
            named.append((name, clause))
        named.sort(key=lambda item: self._named_clause_age_key(item[0]))
        return named

    def _is_visible_clause_set_inductive(self, visible_clauses: Sequence[str]) -> bool:
        final_clauses = [self.safety, *visible_clauses]
        final_base_inv = self._conjunction_expr(final_clauses, include_typeok=True)
        final_target_inv = self._conjunction_expr(final_clauses, include_typeok=False)
        if not self._holds_on_initial_states(final_target_inv):
            return False
        return (
            self._find_final_inductive_counterexample(final_base_inv, final_target_inv)
            is None
        )

    def _greedy_minimize_final_frame_clauses(self, level: int) -> None:
        named_clauses = self._visible_frame_named_clauses_old_to_new(level)
        if not named_clauses:
            return

        kept = list(named_clauses)
        removed: List[Tuple[str, str]] = []
        for name, clause in list(named_clauses):
            trial = [
                (trial_name, trial_clause)
                for trial_name, trial_clause in kept
                if trial_clause != clause
            ]
            if self._is_visible_clause_set_inductive(
                [trial_clause for _, trial_clause in trial]
            ):
                kept = trial
                removed.append((name, clause))

        if not removed:
            return

        self._replace_frame(level, [clause for _, clause in kept])
        logging.info(
            "Final clause minimization removed=%d kept=%d removed_clauses=%s",
            len(removed),
            len(kept),
            [name for name, _ in removed],
        )

    def get_output_conjuncts(self) -> List[Tuple[str, str]]:
        if self.strengthening_conjuncts:
            return list(self.strengthening_conjuncts)
        if self.frames:
            return self._all_named_clauses(self._visible_frame_clauses(1))
        return []

    def _update_status_box(self, **kwargs) -> None:
        active_frame = kwargs.get("current_round")
        if active_frame is None:
            if self._inductive_frame_level is not None:
                active_frame = self._inductive_frame_level
            elif self.frames:
                active_frame = len(self.frames) - 1
            else:
                active_frame = 0
        kwargs.setdefault("conjuncts", self.strengthening_conjuncts)
        kwargs.setdefault("frame_count", max(len(self.frames) - 1, 0))
        kwargs.setdefault(
            "frame_clause_counts",
            [
                (frame.level, len(self._visible_frame_clauses(frame.level)))
                for frame in self.frames
            ],
        )
        kwargs.setdefault(
            "active_frame_clause_count",
            (
                len(self._visible_frame_clauses(active_frame))
                if 0 <= active_frame < len(self.frames)
                else 0
            ),
        )
        kwargs.setdefault(
            "display_frame_level",
            (
                self._inductive_frame_level
                if self._inductive_frame_level is not None
                else 1 if self.frames else None
            ),
        )
        kwargs.setdefault("output_frame_level", self._inductive_frame_level)
        kwargs.setdefault("admitted_clauses", self.admitted_clauses)
        kwargs.setdefault("push_successes", self.push_successes)
        kwargs.setdefault("push_failures", self.push_failures)
        kwargs.setdefault("relative_checks", self.relative_checks)
        self.status_box.update(**kwargs)

    def _refresh_display_conjuncts(self, emit_snapshot: bool = True) -> None:
        if self.frames:
            self.strengthening_conjuncts = self._all_named_clauses(
                self._visible_frame_clauses(1)
            )
        self._update_status_box(
            conjuncts=self.strengthening_conjuncts,
            emit_snapshot=emit_snapshot,
        )

    def _set_output_frame(self, level: int) -> None:
        self._inductive_frame_level = level
        self.strengthening_conjuncts = self._all_named_clauses(
            self._visible_frame_clauses(level)
        )
        self._update_status_box(
            conjuncts=self.strengthening_conjuncts,
            current_round=level,
        )

    def _init_frames(self) -> None:
        self.frames = [IC3Frame(0, tuple()), IC3Frame(1, (self.safety,))]
        self._prompt_cti_display_counts.clear()
        self._prompt_cti_known_keys.clear()
        self._frontier_seen_pre_states.clear()
        self._refresh_display_conjuncts()
        self._update_status_box(stage="ready", current_round=1)

    def _ensure_frame(self, level: int) -> None:
        while len(self.frames) <= level:
            self.frames.append(IC3Frame(len(self.frames), tuple()))

    def _frame_clauses(self, level: int) -> Tuple[str, ...]:
        self._ensure_frame(level)
        return self.frames[level].clauses

    def _replace_frame(self, level: int, clauses: Iterable[str]) -> bool:
        self._ensure_frame(level)
        normalized_inputs = list(clauses)
        if level > 0 and self.safety not in normalized_inputs:
            normalized_inputs.append(self.safety)
        normalized = self._normalize_clauses(normalized_inputs)
        if self.frames[level].clauses == normalized:
            return False
        self.frames[level] = IC3Frame(level, normalized)
        return True

    def _append_empty_frame(self) -> int:
        level = len(self.frames)
        self.frames.append(IC3Frame(level, (self.safety,)))
        return level

    def _add_clause_to_frame(
        self, level: int, clause: str, emit_snapshot: bool = True
    ) -> bool:
        if clause in self._invalidated_clauses:
            return False
        clauses = set(self._frame_clauses(level))
        before = len(clauses)
        clauses.add(clause)
        changed = self._replace_frame(level, clauses)
        if changed and level == 1:
            self._refresh_display_conjuncts(emit_snapshot=emit_snapshot)
        return changed or len(clauses) != before

    def _insert_clause_up_to_level(
        self, level: int, clause: str, emit_snapshot: bool = True
    ) -> bool:
        inserted = False
        self._all_named_clauses([clause])
        for frame_level in range(1, min(level, len(self.frames) - 1) + 1):
            inserted = (
                self._add_clause_to_frame(
                    frame_level,
                    clause,
                    emit_snapshot=emit_snapshot,
                )
                or inserted
            )
        if inserted:
            self.admitted_clauses += 1
            self._refresh_display_conjuncts(emit_snapshot=emit_snapshot)
        return inserted

    def _find_fixpoint_level(self) -> Optional[int]:
        for level in range(1, len(self.frames) - 1):
            if self.frames[level].clauses == self.frames[level + 1].clauses:
                if self._confirm_fixpoint_level(level):
                    return level
        return None

    def _find_exact_frontier_counterexamples(self, level: int) -> Set[CTI]:
        self.exact_query_count += 1
        with self._timer("exact_query_duration_secs"):
            return self._run_ic3_query_ctis(
                f"FrontierL{level}ExactFixpoint",
                base_pred=self._frame_base_expr(level),
                bad_pred=self._negate_expr(self.safety),
                collect_all_runs=True,
                require_one_step_transition=True,
            )

    def _find_exact_clause_push_counterexample(
        self, level: int, clause: str
    ) -> Optional[CTI]:
        self.exact_query_count += 1
        with self._timer("exact_query_duration_secs"):
            return self._run_ic3_query(
                f"ClauseL{level}ExactFixpoint",
                base_pred=self._frame_base_expr(level),
                bad_pred=self._negate_expr(clause),
                require_one_step_transition=True,
            )

    def _confirm_fixpoint_level(self, level: int) -> bool:
        frontier_ctis = self._filter_frame_excluded_ctis(
            level,
            sorted(self._find_exact_frontier_counterexamples(level)),
            context="exact fixpoint frontier",
        )
        if frontier_ctis:
            first_cti = frontier_ctis[0]
            logging.info(
                "Rejected fixpoint level=%d due to exact frontier witnesses=%d first_pre=%s first_post=%s",
                level,
                len(frontier_ctis),
                first_cti.getCTIStateString(),
                first_cti.getPostStateString(),
            )
            raise TLCError(
                "Fixpoint confirmation failed at level "
                f"{level}: exact frontier witness exists despite equal adjacent frames.",
                tlc_output=[
                    f"first_pre={first_cti.getCTIStateString()}",
                    f"first_post={first_cti.getPostStateString()}",
                ],
            )
        for clause in list(self._frame_clauses(level)):
            push_cti = self._find_exact_clause_push_counterexample(level, clause)
            if push_cti is None:
                continue
            if self._counterexample_starts_from_initial_state(
                push_cti
            ) and not self._state_violates_expr(
                self.safety, push_cti.getPostStateString()
            ):
                self._raise_unsound_clause_admission(
                    reason=f"exact push witness at fixpoint level={level}",
                    frame_level=level,
                    counterexample=push_cti,
                    violated_clauses=[clause],
                )
            logging.info(
                "Rejected fixpoint level=%d due to exact push witness clause=%s pre=%s post=%s",
                level,
                clause,
                push_cti.getCTIStateString(),
                push_cti.getPostStateString(),
            )
            raise TLCError(
                "Fixpoint confirmation failed at level "
                f"{level}: exact clause-push witness exists despite equal adjacent frames.",
                tlc_output=[
                    f"clause={clause}",
                    f"pre={push_cti.getCTIStateString()}",
                    f"post={push_cti.getPostStateString()}",
                ],
            )
        return True

    def _current_strengthening_clauses(self) -> List[str]:
        return [clause for _, clause in self.strengthening_conjuncts]

    @staticmethod
    def _append_operator_expr(module_lines: List[str], name: str, expr: str) -> None:
        module_lines.append(f"{name} ==")
        if not expr:
            module_lines.append("    TRUE")
            return
        for line in expr.splitlines():
            module_lines.append(f"    {line}")

    @staticmethod
    def _parenthesize_expr(expr: str) -> str:
        stripped = expr.strip()
        if not stripped:
            return "TRUE"
        if "\n" in stripped:
            return "(\n" + textwrap.indent(stripped, "   ") + "\n)"
        return f"({stripped})"

    @staticmethod
    def _split_conjunction_terms(expr: str) -> Optional[List[str]]:
        stripped = expr.strip()
        if not stripped or "\n" not in stripped:
            return None

        lines = [line.rstrip() for line in stripped.splitlines() if line.strip()]
        if not lines or not lines[0].lstrip().startswith("/\\"):
            return None

        terms: List[str] = []
        current: List[str] = []
        paren_depth = 0

        for raw_line in lines:
            top_level_conj = raw_line.startswith("/\\") and current and paren_depth == 0
            if top_level_conj:
                terms.append("\n".join(current).strip())
                current = []

            if raw_line.startswith("/\\"):
                current.append(raw_line[2:].lstrip())
            else:
                current.append(raw_line)

            paren_depth += raw_line.count("(") - raw_line.count(")")
            if paren_depth < 0:
                return None

        if paren_depth != 0:
            return None
        if current:
            terms.append("\n".join(current).strip())
        return terms or None

    @staticmethod
    def _state_string_to_lines(state_str: str) -> List[str]:
        if not state_str:
            return []
        return [
            f"/\\ {piece.strip()}"
            for piece in state_str.strip().split("/\\ ")
            if piece.strip()
        ]

    def _state_string_to_expr(self, state_str: str) -> str:
        lines = self._state_string_to_lines(state_str)
        return "\n".join(lines) if lines else "TRUE"

    def _state_as_cti(self, state_str: str) -> CTI:
        return CTI(
            cti_str=state_str,
            cti_lines=self._state_string_to_lines(state_str),
        )

    def _clauses_violated_by_state(
        self, clauses: Sequence[str], state_str: str
    ) -> List[str]:
        ordered_clauses = self._normalize_clauses(clauses)
        if not ordered_clauses or not state_str:
            return []
        state_cti = self._state_as_cti(state_str)
        coverage_map = self._compute_clause_coverage_map(ordered_clauses, [state_cti])
        return [clause for clause in ordered_clauses if coverage_map.get(clause)]

    def _state_violates_expr(self, expr: str, state_str: str) -> bool:
        return bool(self._clauses_violated_by_state([expr], state_str))

    def _counterexample_starts_from_initial_state(self, cti: CTI) -> bool:
        pre_state = cti.getCTIStateString()
        if not pre_state:
            return False
        return self._holds_on_initial_states(self._state_string_to_expr(pre_state))

    def _raise_unsound_clause_admission(
        self,
        *,
        reason: str,
        frame_level: int,
        counterexample: CTI,
        violated_clauses: Sequence[str],
    ) -> None:
        clauses = self._normalize_clauses(violated_clauses)
        logging.error(
            "IC3 soundness violation after %s frame=%d clauses=%d pre=%s post=%s",
            reason,
            frame_level,
            len(clauses),
            counterexample.getCTIStateString(),
            counterexample.getPostStateString(),
        )
        tlc_output = [
            "Exact witness from an initial state reaches a safe successor that "
            "violates a learned clause.",
            "Refusing to mutate IC3 frames in place because that is unsound.",
            f"frame={frame_level}",
            f"pre={counterexample.getCTIStateString()}",
            f"post={counterexample.getPostStateString()}",
        ]
        if clauses:
            tlc_output.append(f"violated_clauses={list(clauses)}")
        raise TLCError(
            "IC3 soundness violation: admitted clause is contradicted by an exact "
            "initial-state witness; aborting instead of weakening frames in place.",
            tlc_output=tlc_output,
        )

    @staticmethod
    def _negate_expr(expr: str) -> str:
        stripped = expr.strip()
        conjunct_terms = InductiveInvGen._split_conjunction_terms(stripped)
        if conjunct_terms is not None:
            first_term, *remaining_terms = conjunct_terms
            body_lines = [f"   {first_term}"]
            body_lines.extend(f"   /\\ {term}" for term in remaining_terms)
            return "~(\n" + "\n".join(body_lines) + "\n   )"
        if "\n" in stripped:
            return f"~(\n{stripped}\n)"
        return f"~({stripped})"

    @staticmethod
    def _format_definition_expr(expr: str, indent: str = "    ") -> str:
        stripped = expr.strip()
        if "\n" not in stripped:
            return stripped
        return "\n" + textwrap.indent(stripped, indent)

    def _apalache_model_consts_block(self) -> str:
        if not self.model_consts or "\\* @type:" in self.model_consts:
            return self.model_consts
        names: List[str] = []
        for raw_line in self.model_consts.splitlines():
            match = re.match(r"^\s*CONSTANTS?\s+(.+?)\s*$", raw_line)
            if not match:
                continue
            names.extend(
                name.strip() for name in match.group(1).split(",") if name.strip()
            )
        if not names:
            return self.model_consts
        lines = ["CONSTANT"]
        for index, name in enumerate(names):
            suffix = "," if index < len(names) - 1 else ""
            lines.append("    \\* @type: Str;")
            lines.append(f"    {name}{suffix}")
        return "\n".join(lines)

    def _model_const_names(self) -> Set[str]:
        names: Set[str] = set()
        for raw_line in self.model_consts.splitlines():
            match = re.match(r"^\s*CONSTANTS?\s+(.+?)\s*$", raw_line)
            if not match:
                continue
            names.update(
                name.strip() for name in match.group(1).split(",") if name.strip()
            )
        return names

    def _rewrite_apalache_model_const_tuples(
        self, expr: Optional[str]
    ) -> Tuple[Optional[str], Set[int]]:
        if expr is None:
            return None, set()
        model_const_names = self._model_const_names()
        if not model_const_names:
            return expr, set()

        used_arities: Set[int] = set()
        tuple_pattern = re.compile(
            r"<<\s*([A-Za-z_][A-Za-z0-9_]*(?:\s*,\s*[A-Za-z_][A-Za-z0-9_]*)+)\s*>>"
        )

        def _replace(match: re.Match[str]) -> str:
            elements = [item.strip() for item in match.group(1).split(",")]
            if any(element not in model_const_names for element in elements):
                return match.group(0)
            used_arities.add(len(elements))
            return f"I3DPTuple{len(elements)}(" + ", ".join(elements) + ")"

        return tuple_pattern.sub(_replace, expr), used_arities

    @staticmethod
    def _choose_fresh_prefixed_name(used_names: Set[str], base_name: str) -> str:
        if base_name not in used_names:
            return base_name
        suffix = 0
        while True:
            candidate = f"{base_name}_{suffix}"
            if candidate not in used_names:
                return candidate
            suffix += 1

    def _apalache_tuple_helper_defs(self, arities: Sequence[int]) -> List[str]:
        lines: List[str] = []
        reserved_names = self._reserved_identifier_names()
        for arity in sorted(set(arities)):
            if arity < 2:
                continue
            used_names = set(reserved_names)
            arg_names: List[str] = []
            for index in range(1, arity + 1):
                base_name = f"i3dpTupleArg{index}"
                arg_name = self._choose_fresh_prefixed_name(used_names, base_name)
                used_names.add(arg_name)
                arg_names.append(arg_name)
            arg_sig = ", ".join(["Str"] * arity)
            tuple_sig = ", ".join(["Str"] * arity)
            tuple_body = ", ".join(arg_names)
            lines.append(f"\\* @type: ({arg_sig}) => <<{tuple_sig}>>;")
            lines.append(f"I3DPTuple{arity}({', '.join(arg_names)}) ==")
            lines.append(f"    <<{tuple_body}>>")
            lines.append("")
        if lines:
            lines.pop()
        return lines

    def _conjunction_expr(
        self, clauses: Sequence[str], *, include_typeok: bool = False
    ) -> str:
        parts = [clause for clause in clauses if clause]
        if include_typeok:
            parts = [self._current_typeok_name()] + parts
        if not parts:
            return "TRUE"
        conjunction_lines: List[str] = []
        for part in parts:
            if part.lstrip().startswith("~("):
                negated_lines = part.splitlines()
                conjunction_lines.append(f"/\\ {negated_lines[0].strip()}")
                conjunction_lines.extend(line.rstrip() for line in negated_lines[1:])
                continue
            conjunction_terms = self._split_conjunction_terms(part)
            if conjunction_terms is not None:
                conjunction_lines.extend(f"/\\ {term}" for term in conjunction_terms)
                continue
            conjunction_lines.append(f"/\\ {self._parenthesize_expr(part)}")
        return "\n".join(conjunction_lines)

    def _frame_base_expr(self, level: int) -> str:
        if level <= 0:
            return "Init"
        return self._conjunction_expr(
            list(self._frame_clauses(level)),
            include_typeok=True,
        )

    def _build_cti_query_module(
        self,
        module_tag: str,
        query_seed: int,
        base_clauses: Sequence[str],
        target_clauses: Sequence[str],
    ) -> Tuple[str, str, str]:
        spec_base_name = f"{self.specname}_{module_tag}_{query_seed}"
        spec_rel_name = f"{self._conf.gen_tla_dir_name}/{spec_base_name}"
        module_lines = [
            f"---- MODULE {spec_base_name} ----",
            f"EXTENDS {self.specname},Naturals,TLC",
            "",
        ]
        if self.model_consts:
            module_lines.append(self.model_consts)
            module_lines.append("")
        module_lines.append("InvStrengthened ==")
        module_lines.append("    /\\ TRUE")
        for clause in target_clauses:
            module_lines.append(f"    /\\ {self._parenthesize_expr(clause)}")
        module_lines.append("")
        module_lines.append("IndCand ==")
        typeok_terms = self._split_conjunction_terms(self._current_typeok_name())
        if typeok_terms is not None:
            module_lines.extend(f"    /\\ {term}" for term in typeok_terms)
        else:
            module_lines.append(
                f"    /\\ {self._parenthesize_expr(self._current_typeok_name())}"
            )
        for clause in base_clauses:
            module_lines.append(f"    /\\ {self._parenthesize_expr(clause)}")
        module_lines.append("====")
        return spec_base_name, spec_rel_name, "\n".join(module_lines) + "\n"

    def _build_ic3_query_module(
        self,
        module_tag: str,
        query_seed: int,
        *,
        base_pred: str,
        bad_pred: str,
        clause_pred: Optional[str] = None,
        target_inv_expr: Optional[str] = None,
        next_expr: str = "Next",
        require_one_step_transition: bool = False,
        include_model_consts: bool = True,
        extends_module_name: Optional[str] = None,
    ) -> Tuple[str, str, str]:
        spec_base_name = f"{self.specname}_{module_tag}_{query_seed}"
        spec_rel_name = f"{self._conf.gen_tla_dir_name}/{spec_base_name}"
        base_module_name = extends_module_name or self.specname
        set_as_fun_helpers = extract_set_as_fun_helpers(
            (base_pred, bad_pred, clause_pred, target_inv_expr, next_expr)
        )
        apalache_tuple_arities: Set[int] = set()
        if extends_module_name and extends_module_name.endswith("_ApalacheBase"):
            base_pred, arities = self._rewrite_apalache_model_const_tuples(base_pred)
            apalache_tuple_arities.update(arities)
            bad_pred, arities = self._rewrite_apalache_model_const_tuples(bad_pred)
            apalache_tuple_arities.update(arities)
            clause_pred, arities = self._rewrite_apalache_model_const_tuples(
                clause_pred
            )
            apalache_tuple_arities.update(arities)
            target_inv_expr, arities = self._rewrite_apalache_model_const_tuples(
                target_inv_expr
            )
            apalache_tuple_arities.update(arities)
            next_expr, arities = self._rewrite_apalache_model_const_tuples(next_expr)
            apalache_tuple_arities.update(arities)
        module_lines = [
            f"---- MODULE {spec_base_name} ----",
            f"EXTENDS {base_module_name},Naturals,TLC",
            "",
        ]
        if include_model_consts and self.model_consts:
            model_consts_block = self.model_consts
            if extends_module_name and extends_module_name.endswith("_ApalacheBase"):
                model_consts_block = self._apalache_model_consts_block()
            module_lines.append(model_consts_block)
            module_lines.append("")
        missing_set_as_fun_helpers = [
            helper_name
            for helper_name in set_as_fun_helpers
            if not self._spec_defines_operator(helper_name)
        ]
        if missing_set_as_fun_helpers:
            module_lines.extend(
                render_set_as_fun_helper_defs(missing_set_as_fun_helpers)
            )
            module_lines.append("")
        if apalache_tuple_arities:
            module_lines.extend(self._apalache_tuple_helper_defs(apalache_tuple_arities))
            module_lines.append("")
        self._append_operator_expr(module_lines, "BasePred", base_pred)
        module_lines.append("")
        self._append_operator_expr(module_lines, "BadPred", bad_pred)
        module_lines.append("")
        effective_clause_pred = clause_pred or self._negate_expr("BadPred")
        self._append_operator_expr(module_lines, "ClausePred", effective_clause_pred)
        module_lines.append("")
        effective_query_init = "BasePred"
        effective_target_inv = target_inv_expr or "ClausePred"
        if not require_one_step_transition:
            self._append_operator_expr(module_lines, "QueryInit", effective_query_init)
            module_lines.append("")
            self._append_operator_expr(module_lines, "QueryNext", next_expr)
            module_lines.append("")
            self._append_operator_expr(module_lines, "TargetInv", effective_target_inv)
            module_lines.append("====")
            module_text = "\n".join(module_lines) + "\n"
            module_text = self._strip_apalache_unsupported_type_comments(module_text)
            return spec_base_name, spec_rel_name, module_text

        state_tuple_expr = self._extract_state_tuple_expr()
        module_lines.append("VARIABLE")
        module_lines.append("    \\* @type: Int;")
        module_lines.append("    i3dpQueryStep")
        module_lines.append("")
        self._append_operator_expr(module_lines, "InnerQueryInit", effective_query_init)
        module_lines.append("")
        self._append_operator_expr(module_lines, "InnerQueryNext", next_expr)
        module_lines.append("")
        self._append_operator_expr(module_lines, "InnerTargetInv", effective_target_inv)
        module_lines.append("")
        self._append_operator_expr(
            module_lines,
            "QueryInit",
            "/\\ InnerQueryInit\n/\\ i3dpQueryStep = 0",
        )
        module_lines.append("")
        self._append_operator_expr(
            module_lines,
            "QueryNext",
            "\\/ /\\ i3dpQueryStep = 0\n"
            "   /\\ InnerQueryNext\n"
            "   /\\ i3dpQueryStep' = 1\n"
            "   \\/ /\\ i3dpQueryStep = 1\n"
            f"      /\\ UNCHANGED {state_tuple_expr}\n"
            "      /\\ i3dpQueryStep' = 1",
        )
        module_lines.append("")
        self._append_operator_expr(
            module_lines,
            "TargetInv",
            "(i3dpQueryStep = 0) \\/ InnerTargetInv",
        )
        module_lines.append("====")
        module_text = "\n".join(module_lines) + "\n"
        module_text = self._strip_apalache_unsupported_type_comments(module_text)
        return spec_base_name, spec_rel_name, module_text

    def _build_apalache_invariant_module(
        self,
        module_tag: str,
        query_seed: int,
        named_invariants: Sequence[Tuple[str, str]],
    ) -> Tuple[str, str, str]:
        spec_base_name = f"{self.specname}_{module_tag}_{query_seed}"
        spec_rel_name = f"{self._conf.gen_tla_dir_name}/{spec_base_name}"
        apalache_base_module = self._ensure_apalache_base_module()
        set_as_fun_helpers = extract_set_as_fun_helpers(
            expr for _, expr in named_invariants
        )
        rewritten_invariants: List[Tuple[str, str]] = []
        apalache_tuple_arities: Set[int] = set()
        for name, expr in named_invariants:
            rewritten_expr, arities = self._rewrite_apalache_model_const_tuples(expr)
            apalache_tuple_arities.update(arities)
            rewritten_invariants.append((name, rewritten_expr or expr))

        module_lines = [
            f"---- MODULE {spec_base_name} ----",
            f"EXTENDS {apalache_base_module},Naturals,TLC",
            "",
        ]
        if self.model_consts:
            module_lines.append(self._apalache_model_consts_block())
            module_lines.append("")
        missing_set_as_fun_helpers = [
            helper_name
            for helper_name in set_as_fun_helpers
            if not self._spec_defines_operator(helper_name)
        ]
        if missing_set_as_fun_helpers:
            module_lines.extend(
                render_set_as_fun_helper_defs(missing_set_as_fun_helpers)
            )
            module_lines.append("")
        if apalache_tuple_arities:
            module_lines.extend(self._apalache_tuple_helper_defs(apalache_tuple_arities))
            module_lines.append("")
        for index, (name, expr) in enumerate(rewritten_invariants):
            self._append_operator_expr(module_lines, name, expr)
            if index < len(rewritten_invariants) - 1:
                module_lines.append("")
        module_lines.append("====")
        module_text = "\n".join(module_lines) + "\n"
        module_text = self._strip_apalache_unsupported_type_comments(module_text)
        return spec_base_name, spec_rel_name, module_text

    def _write_apalache_invariant_check_files(
        self,
        module_tag: str,
        query_seed: int,
        named_invariants: Sequence[Tuple[str, str]],
    ) -> Tuple[Path, Path, str]:
        spec_base_name, spec_rel_name, module_text = self._build_apalache_invariant_module(
            module_tag,
            query_seed,
            named_invariants,
        )
        gen_tla_dir = self._conf.get_gen_tla_dir()
        spec_base_path = gen_tla_dir / spec_base_name
        module_path = spec_base_path.with_suffix(".tla")
        cfg_path = spec_base_path.with_suffix(".cfg")
        module_path.write_text(module_text, encoding="utf-8")

        cfg_lines = ["INIT Init", "NEXT Next"]
        if self.constants:
            cfg_lines.extend(self.constants.rstrip("\n").splitlines())
        cfg_path.write_text("\n".join(cfg_lines) + "\n", encoding="utf-8")
        return module_path, cfg_path, spec_rel_name

    def _get_spec_file_path(self) -> Path:
        spec_dir = Path(self.specdir) if self.specdir else Path(".")
        return spec_dir / f"{self.specname}.tla"

    def _read_spec_text(self) -> Optional[str]:
        spec_path = self._get_spec_file_path()
        if not spec_path.exists():
            return None
        try:
            return spec_path.read_text()
        except OSError:
            return None

    def _spec_defines_operator(self, name: str) -> bool:
        if not name:
            return False
        spec_text = self._read_spec_text()
        if spec_text is None:
            return False
        return bool(
            re.search(
                rf"(?m)^\s*{re.escape(name)}(?:\([^)]*\))?\s*==",
                spec_text,
            )
        )

    def _sanitize_spec_text_for_apalache(self, spec_text: str, module_name: str) -> str:
        sanitized = re.sub(
            rf"(?m)^(?P<prefix>-+\s*MODULE\s+){re.escape(self.specname)}(?P<suffix>\s*-+)\s*$",
            rf"\g<prefix>{module_name}\g<suffix>",
            spec_text,
            count=1,
        )

        def _rewrite_extends(match: re.Match) -> str:
            modules = [item.strip() for item in match.group(1).split(",")]
            modules = [item for item in modules if item and item != "Randomization"]
            return "EXTENDS " + ", ".join(modules)

        sanitized = re.sub(
            r"(?m)^EXTENDS\s+(.+)$",
            _rewrite_extends,
            sanitized,
            count=1,
        )

        sanitized = re.sub(
            r"(?m)^\s*\\\* @type: .*\$[A-Z][A-Za-z0-9_]*.*\n", "", sanitized
        )

        if "TypeOKRandom" in sanitized and self._spec_defines_operator("TypeOK"):
            sanitized = re.sub(
                r"(?ms)^TypeOKRandom[A-Za-z0-9_]*\s*==.*?(?=^[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s*==|^====)",
                lambda match: match.group(0).split("==", 1)[0].strip() + " ==\n    TypeOK\n\n",
                sanitized,
            )
        sanitized = self._replace_apalache_randomization_helpers(sanitized)
        sanitized = self._annotate_apalache_constant_types(sanitized)
        sanitized = self._annotate_apalache_variable_types(sanitized)
        sanitized = self._rewrite_existing_apalache_type_comments(sanitized)
        sanitized = self._rewrite_record_variable_type_comments(sanitized)
        sanitized = self._strip_apalache_unsupported_type_comments(sanitized)
        return sanitized

    @staticmethod
    def _replace_apalache_randomization_helpers(text: str) -> str:
        header_pattern = re.compile(
            r"(?m)^(?P<header>[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s*==)"
        )
        matches = list(header_pattern.finditer(text))
        if not matches:
            return text

        rewritten: List[str] = []
        cursor = 0
        for index, match in enumerate(matches):
            rewritten.append(text[cursor : match.start()])
            body_start = match.end()
            body_end = len(text)
            if index + 1 < len(matches):
                body_end = matches[index + 1].start()
            else:
                end_marker = re.search(r"(?m)^====\s*$", text[body_start:])
                if end_marker is not None:
                    body_end = body_start + end_marker.start()
            body = text[body_start:body_end]
            if "RandomSubset" in body or "RandomSetOfSubsets" in body:
                rewritten.append(match.group("header") + "\n    {}\n\n")
            else:
                rewritten.append(text[match.start() : body_end])
            cursor = body_end
        rewritten.append(text[cursor:])
        return "".join(rewritten)

    @staticmethod
    def _strip_apalache_unsupported_type_comments(text: str) -> str:
        return re.sub(
            r"(?m)^\s*\\\* @type: (?:.*\$[A-Z][A-Za-z0-9_]*.*|.*\bRecord\b.*|.*\(<<.*>>\s*->.*)\n",
            "",
            text,
        )

    @classmethod
    def _annotate_apalache_variable_types(cls, text: str) -> str:
        type_map = cls._infer_apalache_variable_types(text)
        if not type_map:
            return text
        alias_defs: Dict[str, str] = {}
        lines = text.splitlines()
        rewritten: List[str] = []
        changed = False
        in_variable_block = False
        for line in lines:
            if re.match(r"^\s*VARIABLES?\s*$", line):
                in_variable_block = True
                rewritten.append(line)
                continue
            if in_variable_block and "==" in line:
                in_variable_block = False
            match = re.match(
                r"^(?P<indent>\s*)VARIABLES?\s+(?P<name>[A-Za-z_][A-Za-z0-9_]*)\s*(?:\\\*.*)?$",
                line,
            )
            if not match or "@type:" in line:
                bare_var_match = (
                    re.match(
                        r"^(?P<indent>\s*)(?P<name>[A-Za-z_][A-Za-z0-9_]*)(?P<comma>,?)\s*$",
                        line,
                    )
                    if in_variable_block and "@type:" not in line
                    else None
                )
                if bare_var_match is None:
                    rewritten.append(line)
                    continue
                var_name = bare_var_match.group("name")
                apalache_type = type_map.get(var_name)
                if apalache_type is None or (
                    rewritten and "@type:" in rewritten[-1]
                ):
                    rewritten.append(line)
                    continue
                apalache_type = cls._rewrite_apalache_type_expr_with_aliases(
                    apalache_type,
                    alias_defs,
                )
                indent = bare_var_match.group("indent")
                rewritten.extend(
                    [
                        f"{indent}\\* @type: {apalache_type};",
                        line,
                    ]
                )
                changed = True
                continue
            var_name = match.group("name")
            apalache_type = type_map.get(var_name)
            if apalache_type is None:
                rewritten.append(line)
                continue
            apalache_type = cls._rewrite_apalache_type_expr_with_aliases(
                apalache_type,
                alias_defs,
            )
            indent = match.group("indent")
            rewritten.extend(
                [
                    f"{indent}VARIABLE",
                    f"{indent}    \\* @type: {apalache_type};",
                    f"{indent}    {var_name}",
                ]
            )
            changed = True
        if not changed:
            return text
        rewritten_text = "\n".join(rewritten) + ("\n" if text.endswith("\n") else "")
        if alias_defs:
            rewritten_text = cls._insert_apalache_type_aliases(
                rewritten_text,
                alias_defs,
            )
        return rewritten_text

    @staticmethod
    def _rewrite_apalache_type_expr_with_aliases(
        type_expr: str,
        alias_defs: Dict[str, str],
    ) -> str:
        rewritten = type_expr
        if "<<Str, <<Int, Str>>>" in rewritten:
            alias_defs.setdefault("i3dpBallot", "<<Int, Str>>")
            alias_defs.setdefault("i3dpValueBallot", "<<Str, $i3dpBallot>>")
            rewritten = rewritten.replace(
                "<<Str, <<Int, Str>>>",
                "$i3dpValueBallot",
            )
        if "<<Int, Str>>" in rewritten:
            alias_defs.setdefault("i3dpBallot", "<<Int, Str>>")
            rewritten = rewritten.replace("<<Int, Str>>", "$i3dpBallot")
        if "<<Str, $i3dpBallot>>" in rewritten:
            alias_defs.setdefault("i3dpValueBallot", "<<Str, $i3dpBallot>>")
            rewritten = rewritten.replace("<<Str, $i3dpBallot>>", "$i3dpValueBallot")
        return rewritten

    @staticmethod
    def _insert_apalache_type_aliases(
        text: str,
        alias_defs: Dict[str, str],
    ) -> str:
        if re.search(r"(?m)^\* @typeAlias:", text):
            return text
        alias_lines = [
            f"\\* @typeAlias: {name} = {definition};"
            for name, definition in alias_defs.items()
        ]
        alias_lines.extend(["i3dpApalacheTypeAliases == TRUE", ""])
        alias_block = "\n".join(alias_lines)
        extends_match = re.search(r"(?m)^EXTENDS\s+.+$", text)
        if extends_match is None:
            return alias_block + "\n" + text
        insert_at = extends_match.end()
        return text[:insert_at] + "\n\n" + alias_block + text[insert_at:]

    @classmethod
    def _rewrite_existing_apalache_type_comments(cls, text: str) -> str:
        alias_defs: Dict[str, str] = {}
        rewritten_lines: List[str] = []
        changed = False
        for line in text.splitlines():
            match = re.match(r"^(?P<indent>\s*)\\\* @type: (?P<type_expr>.*);$", line)
            if not match:
                rewritten_lines.append(line)
                continue
            rewritten_type = cls._rewrite_apalache_type_expr_with_aliases(
                match.group("type_expr"),
                alias_defs,
            )
            rewritten_lines.append(f"{match.group('indent')}\\* @type: {rewritten_type};")
            changed = changed or rewritten_type != match.group("type_expr")
        rewritten_text = "\n".join(rewritten_lines) + ("\n" if text.endswith("\n") else "")
        if alias_defs:
            rewritten_text = cls._insert_apalache_type_aliases(
                rewritten_text,
                alias_defs,
            )
        return rewritten_text if changed or alias_defs else text

    @classmethod
    def _rewrite_record_variable_type_comments(cls, text: str) -> str:
        type_map = cls._infer_apalache_variable_types(text)
        if not type_map:
            return text
        alias_defs: Dict[str, str] = {}
        lines = text.splitlines()
        rewritten = list(lines)
        changed = False
        for index, line in enumerate(lines[:-1]):
            match = re.match(r"^(?P<indent>\s*)\\\* @type: (?P<type_expr>.*);$", line)
            if not match or "Record" not in match.group("type_expr"):
                continue
            next_match = re.match(
                r"^(?P<indent>\s*)(?P<name>[A-Za-z_][A-Za-z0-9_]*)(?P<comma>,?)\s*$",
                lines[index + 1],
            )
            if next_match is None:
                continue
            inferred_type = type_map.get(next_match.group("name"))
            if inferred_type is None:
                continue
            inferred_type = cls._rewrite_apalache_type_expr_with_aliases(
                inferred_type,
                alias_defs,
            )
            rewritten[index] = f"{match.group('indent')}\\* @type: {inferred_type};"
            changed = True
        rewritten_text = "\n".join(rewritten) + ("\n" if text.endswith("\n") else "")
        if alias_defs:
            rewritten_text = cls._insert_apalache_type_aliases(
                rewritten_text,
                alias_defs,
            )
        return rewritten_text if changed else text

    @classmethod
    def _annotate_apalache_constant_types(cls, text: str) -> str:
        type_map = cls._infer_apalache_constant_types(text)
        if not type_map:
            return text
        lines = text.splitlines()
        rewritten: List[str] = []
        changed = False
        for line in lines:
            match = re.match(
                r"^(?P<indent>\s*)CONSTANTS?\s+(?P<name>[A-Za-z_][A-Za-z0-9_]*)\s*(?:\\\*.*)?$",
                line,
            )
            if not match or "@type:" in line:
                rewritten.append(line)
                continue
            const_name = match.group("name")
            apalache_type = type_map.get(const_name)
            if apalache_type is None:
                rewritten.append(line)
                continue
            indent = match.group("indent")
            rewritten.extend(
                [
                    f"{indent}CONSTANT",
                    f"{indent}    \\* @type: {apalache_type};",
                    f"{indent}    {const_name}",
                ]
            )
            changed = True
        if not changed:
            return text
        return "\n".join(rewritten) + ("\n" if text.endswith("\n") else "")

    @classmethod
    def _infer_apalache_variable_types(cls, text: str) -> Dict[str, str]:
        typeok_body = cls._extract_operator_body(text, "TypeOK")
        if typeok_body is None:
            return {}
        aliases = cls._extract_simple_operator_bodies(text)
        type_map: Dict[str, str] = {}
        for raw_line in typeok_body.splitlines():
            match = re.match(
                r"^\s*/\\\s*([A-Za-z_][A-Za-z0-9_]*)\s+\\in\s+(.+?)\s*$",
                raw_line,
            )
            if not match:
                continue
            apalache_type = cls._infer_apalache_type_expr(
                match.group(2),
                aliases=aliases,
            )
            if apalache_type is not None:
                type_map[match.group(1)] = apalache_type
        return type_map

    @staticmethod
    def _infer_apalache_constant_types(text: str) -> Dict[str, str]:
        typeok_body = InductiveInvGen._extract_operator_body(text, "TypeOK")
        if typeok_body is None:
            return {}
        aliases = InductiveInvGen._extract_simple_operator_bodies(text)
        constant_types: Dict[str, str] = {}
        for raw_line in typeok_body.splitlines():
            match = re.match(
                r"^\s*/\\\s*([A-Za-z_][A-Za-z0-9_]*)\s+\\in\s+(.+?)\s*$",
                raw_line,
            )
            if not match:
                continue
            InductiveInvGen._collect_apalache_constant_types(
                match.group(2),
                aliases=aliases,
                constant_types=constant_types,
            )
        return constant_types

    @staticmethod
    def _extract_operator_body(text: str, name: str) -> Optional[str]:
        match = re.search(
            rf"(?ms)^{re.escape(name)}(?:\([^)]*\))?\s*==\s*(.*?)(?=^[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s*==|^====)",
            text,
        )
        if match is None:
            return None
        return match.group(1).strip()

    @classmethod
    def _extract_simple_operator_bodies(cls, text: str) -> Dict[str, str]:
        aliases: Dict[str, str] = {}
        for match in re.finditer(
            r"(?ms)^([A-Za-z_][A-Za-z0-9_]*)\s*==\s*(.*?)(?=^[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s*==|^====)",
            text,
        ):
            aliases[match.group(1)] = match.group(2).strip()
        return aliases

    @classmethod
    def _infer_apalache_type_expr(
        cls,
        expr: str,
        *,
        aliases: Dict[str, str],
        domain_position: bool = False,
        depth: int = 0,
    ) -> Optional[str]:
        if depth > 4:
            return "Str" if domain_position else None
        stripped = expr.strip()
        while stripped.startswith("(") and stripped.endswith(")"):
            stripped = stripped[1:-1].strip()
        if re.fullmatch(
            r"(?:-?\d+|[A-Za-z_][A-Za-z0-9_]*)\s*\.\.\s*(?:-?\d+|[A-Za-z_][A-Za-z0-9_]*)",
            stripped,
        ):
            return "Int"
        if stripped.startswith("SUBSET "):
            inner_type = cls._infer_apalache_type_expr(
                stripped[len("SUBSET ") :],
                aliases=aliases,
                depth=depth + 1,
            )
            return f"Set({inner_type or 'Str'})"
        if stripped in {"Int", "INTEGER", "Nat", "NATURAL"}:
            return "Int"
        if stripped in {"BOOLEAN", "Bool"} or stripped in {"TRUE", "FALSE"}:
            return "Bool"
        if re.fullmatch(r"-?\d+", stripped):
            return "Int"
        if stripped.startswith('"') and stripped.endswith('"'):
            return "Str"
        if stripped.startswith("{") and stripped.endswith("}"):
            return "Str"
        cartesian_parts = cls._split_top_level_infix(stripped, r"\X")
        if cartesian_parts is not None:
            item_types = [
                cls._infer_apalache_type_expr(
                    part,
                    aliases=aliases,
                    depth=depth + 1,
                )
                or "Str"
                for part in cartesian_parts
            ]
            return "<<" + ", ".join(item_types) + ">>"
        union_parts = cls._split_top_level_infix(stripped, r"\cup")
        if union_parts is not None:
            part_types = [
                cls._infer_apalache_type_expr(
                    part,
                    aliases=aliases,
                    depth=depth + 1,
                )
                for part in union_parts
            ]
            non_null_types = [part_type for part_type in part_types if part_type is not None]
            if not non_null_types:
                return None
            if all(part_type == non_null_types[0] for part_type in non_null_types):
                return non_null_types[0]
            merged_record_type = cls._merge_apalache_record_types(non_null_types)
            if merged_record_type is not None:
                return merged_record_type
            return non_null_types[0]
        if stripped.startswith("Set(") and stripped.endswith(")"):
            inner = stripped[4:-1].strip()
            inner_type = cls._infer_apalache_type_expr(
                inner,
                aliases=aliases,
                depth=depth + 1,
            )
            return f"Set({inner_type or 'Str'})"
        if stripped.startswith("<<") and stripped.endswith(">>"):
            tuple_items = cls._split_top_level_items(stripped[2:-2])
            if not tuple_items:
                return None
            item_types = [
                cls._infer_apalache_type_expr(
                    item,
                    aliases=aliases,
                    depth=depth + 1,
                )
                or "Str"
                for item in tuple_items
            ]
            return "<<" + ", ".join(item_types) + ">>"
        if stripped.startswith("[") and stripped.endswith("]"):
            arrow_parts = cls._split_top_level_arrow(stripped[1:-1].strip())
            if arrow_parts is not None:
                domain_expr, codomain_expr = arrow_parts
                domain_type = cls._infer_apalache_type_expr(
                    domain_expr,
                    aliases=aliases,
                    domain_position=True,
                    depth=depth + 1,
                )
                codomain_type = cls._infer_apalache_type_expr(
                    codomain_expr,
                    aliases=aliases,
                    depth=depth + 1,
                )
                return f"{domain_type or 'Str'} -> {codomain_type or 'Str'}"
            record_fields = []
            for field in cls._split_top_level_items(stripped[1:-1].strip()):
                if ":" not in field:
                    record_fields = []
                    break
                field_name, field_expr = field.split(":", 1)
                field_type = cls._infer_apalache_type_expr(
                    field_expr,
                    aliases=aliases,
                    depth=depth + 1,
                )
                record_fields.append(f"{field_name.strip()}: {field_type or 'Str'}")
            if record_fields:
                return "{" + ", ".join(record_fields) + "}"
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", stripped):
            alias_body = aliases.get(stripped)
            if alias_body is not None:
                inferred = cls._infer_apalache_type_expr(
                    alias_body,
                    aliases=aliases,
                    domain_position=domain_position,
                    depth=depth + 1,
                )
                if inferred is not None:
                    return inferred
            return "Str" if domain_position else "Str"
        return "Str" if domain_position else None

    @classmethod
    def _collect_apalache_constant_types(
        cls,
        expr: str,
        *,
        aliases: Dict[str, str],
        constant_types: Dict[str, str],
        domain_position: bool = False,
        depth: int = 0,
    ) -> None:
        if depth > 4:
            return
        stripped = expr.strip()
        while stripped.startswith("(") and stripped.endswith(")"):
            stripped = stripped[1:-1].strip()
        range_match = re.fullmatch(
            r"(?P<lhs>-?\d+|[A-Za-z_][A-Za-z0-9_]*)\s*\.\.\s*(?P<rhs>-?\d+|[A-Za-z_][A-Za-z0-9_]*)",
            stripped,
        )
        if range_match is not None:
            for group_name in ("lhs", "rhs"):
                token = range_match.group(group_name)
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", token):
                    constant_types.setdefault(token, "Int")
            return
        if stripped.startswith("Set(") and stripped.endswith(")"):
            cls._collect_apalache_constant_types(
                stripped[4:-1],
                aliases=aliases,
                constant_types=constant_types,
                depth=depth + 1,
            )
            return
        if stripped.startswith("<<") and stripped.endswith(">>"):
            for item in cls._split_top_level_items(stripped[2:-2]):
                cls._collect_apalache_constant_types(
                    item,
                    aliases=aliases,
                    constant_types=constant_types,
                    depth=depth + 1,
                )
            return
        if stripped.startswith("[") and stripped.endswith("]"):
            arrow_parts = cls._split_top_level_arrow(stripped[1:-1].strip())
            if arrow_parts is None:
                return
            domain_expr, codomain_expr = arrow_parts
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", domain_expr.strip()):
                domain_name = domain_expr.strip()
                if domain_name not in aliases:
                    constant_types.setdefault(domain_name, "Set(Str)")
            else:
                cls._collect_apalache_constant_types(
                    domain_expr,
                    aliases=aliases,
                    constant_types=constant_types,
                    domain_position=True,
                    depth=depth + 1,
                )
            cls._collect_apalache_constant_types(
                codomain_expr,
                aliases=aliases,
                constant_types=constant_types,
                depth=depth + 1,
            )
            return
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", stripped):
            alias_body = aliases.get(stripped)
            if alias_body is not None:
                cls._collect_apalache_constant_types(
                    alias_body,
                    aliases=aliases,
                    constant_types=constant_types,
                    domain_position=domain_position,
                    depth=depth + 1,
                )

    @staticmethod
    def _split_top_level_items(text: str) -> List[str]:
        items: List[str] = []
        current: List[str] = []
        depth = 0
        for idx, ch in enumerate(text):
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
            elif ch == "<" and idx + 1 < len(text) and text[idx + 1] == "<":
                depth += 1
            elif ch == ">" and idx > 0 and text[idx - 1] == ">":
                depth -= 1
            if ch == "," and depth == 0:
                item = "".join(current).strip()
                if item:
                    items.append(item)
                current = []
                continue
            current.append(ch)
        tail = "".join(current).strip()
        if tail:
            items.append(tail)
        return items

    @staticmethod
    def _split_top_level_arrow(text: str) -> Optional[Tuple[str, str]]:
        depth = 0
        for idx, ch in enumerate(text):
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
            elif ch == "<" and idx + 1 < len(text) and text[idx + 1] == "<":
                depth += 1
            elif ch == ">" and idx > 0 and text[idx - 1] == ">":
                depth -= 1
            if ch == "-" and idx + 1 < len(text) and text[idx + 1] == ">" and depth == 0:
                return text[:idx].strip(), text[idx + 2 :].strip()
        return None

    @staticmethod
    def _split_top_level_infix(text: str, token: str) -> Optional[List[str]]:
        depth = 0
        parts: List[str] = []
        current: List[str] = []
        idx = 0
        while idx < len(text):
            ch = text[idx]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
            elif ch == "<" and idx + 1 < len(text) and text[idx + 1] == "<":
                depth += 1
            elif ch == ">" and idx > 0 and text[idx - 1] == ">":
                depth -= 1
            if depth == 0 and text.startswith(token, idx):
                part = "".join(current).strip()
                if part:
                    parts.append(part)
                current = []
                idx += len(token)
                continue
            current.append(ch)
            idx += 1
        tail = "".join(current).strip()
        if tail:
            parts.append(tail)
        return parts if len(parts) > 1 else None

    @staticmethod
    def _merge_apalache_record_types(record_types: Sequence[str]) -> Optional[str]:
        merged_fields: Dict[str, str] = {}
        for record_type in record_types:
            stripped = record_type.strip()
            if not stripped.startswith("{") or not stripped.endswith("}"):
                return None
            for field in InductiveInvGen._split_top_level_items(stripped[1:-1]):
                if ":" not in field:
                    return None
                field_name, field_type = field.split(":", 1)
                merged_fields.setdefault(field_name.strip(), field_type.strip())
        if not merged_fields:
            return None
        return (
            "{"
            + ", ".join(f"{name}: {field_type}" for name, field_type in merged_fields.items())
            + "}"
        )

    def _ensure_apalache_base_module(self) -> str:
        spec_text = self._read_spec_text()
        if spec_text is None:
            return self.specname
        module_name = f"{self.specname}_ApalacheBase"
        sanitized = self._sanitize_spec_text_for_apalache(spec_text, module_name)
        apalache_base_path = self._conf.get_gen_tla_dir() / f"{module_name}.tla"
        apalache_base_path.write_text(sanitized, encoding="utf-8")
        return module_name

    def _current_typeok_name(self) -> str:
        return self.typeok

    def _extract_state_tuple_expr(self) -> str:
        cached = self._state_tuple_expr_cache
        if cached is not None:
            return cached

        spec_text = self._get_spec_file_path().read_text()
        state_vars: List[str] = []
        collecting = False

        for raw_line in spec_text.splitlines():
            line = raw_line.split("\\*", 1)[0].strip()
            line = re.sub(r"\(\*.*?\*\)", "", line).strip()
            match = re.match(r"^VARIABLES?\b(.*)$", line)
            if match:
                collecting = True
                line = match.group(1).strip()
            elif not collecting:
                continue

            if not line:
                continue
            if "==" in line or line.startswith("----") or line.startswith("===="):
                break
            if not re.fullmatch(r"[A-Za-z0-9_,\s]+", line):
                continue

            state_vars.extend(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", line))

        if not state_vars:
            vars_match = re.search(
                r"(?m)^vars\s*==\s*<<\s*([^>]+?)\s*>>",
                spec_text,
            )
            if vars_match is not None:
                state_vars.extend(
                    re.findall(r"[A-Za-z_][A-Za-z0-9_]*", vars_match.group(1))
                )

        if not state_vars:
            raise ValueError(
                f"Unable to extract state variables from {self._get_spec_file_path()}"
            )

        tuple_expr = f"<<{', '.join(state_vars)}>>"
        self._state_tuple_expr_cache = tuple_expr
        return tuple_expr

    def _log_tlc_error_trace(self, context: str, exc: TLCError) -> None:
        if exc.tlc_output:
            logging.error("%s TLC output follows:", context)
            for line in exc.tlc_output:
                logging.error("[failed tlc] %s", line)
        capture_path = get_tlc_output_capture_path()
        if capture_path is not None:
            logging.error("%s TLC transcript: %s", context, capture_path)

    def _log_apalache_error_trace(self, context: str, exc: ApalacheError) -> None:
        if exc.stdout_lines:
            logging.error("%s Apalache stdout follows:", context)
            for line in exc.stdout_lines:
                logging.error("[failed apalache stdout] %s", line)
        if exc.stderr_lines:
            logging.error("%s Apalache stderr follows:", context)
            for line in exc.stderr_lines:
                logging.error("[failed apalache stderr] %s", line)
        if exc.run_dir is not None:
            logging.error("%s Apalache run dir: %s", context, exc.run_dir)

    def _raise_apalache_query_failure(self, context: str, exc: ApalacheError) -> None:
        self._log_apalache_error_trace(context, exc)
        raise TLCError(
            f"{context} failed with Apalache; refusing to fall back to TLC.",
            tlc_output=[str(exc)],
        )

    def _apalache_typeok_name(self) -> str:
        if self._spec_defines_operator("TypeOK"):
            return "TypeOK"
        return self._current_typeok_name()

    def _apalache_base_pred(self, expr: str) -> str:
        apalache_typeok = self._apalache_typeok_name()
        current_typeok = self._current_typeok_name()
        if apalache_typeok == current_typeok:
            return expr
        return self._replace_identifier(expr, current_typeok, apalache_typeok)

    def _holds_on_initial_states(self, expr: str) -> bool:
        expr_hash = hash(expr)
        cached = self._initial_state_expr_cache.get(expr_hash)
        if cached is not None:
            return cached

        gen_tla_dir = self._conf.get_gen_tla_dir()
        spec_base_name = (
            f"{self.specname}_InitCheck_{self.seed}_{random.randint(0, 10000)}"
        )
        spec_name = f"{self._conf.gen_tla_dir_name}/{spec_base_name}"
        tla_path = gen_tla_dir / f"{spec_base_name}.tla"
        cfg_path = gen_tla_dir / f"{spec_base_name}.cfg"

        module_lines = [
            f"---- MODULE {spec_base_name} ----",
            f"EXTENDS {self.specname}",
            "",
        ]
        if self.model_consts:
            module_lines.extend(self.model_consts.rstrip("\n").splitlines())
            module_lines.append("")
        self._append_operator_expr(
            module_lines,
            "InitCheckNext",
            f"UNCHANGED {self._extract_state_tuple_expr()}",
        )
        module_lines.append("")
        self._append_operator_expr(module_lines, "Inv0", expr)
        module_lines.append("====")
        tla_path.write_text("\n".join(module_lines) + "\n")

        cfg_lines = ["INIT Init", "NEXT InitCheckNext"]
        if self.constants:
            cfg_lines.extend(self.constants.rstrip("\n").splitlines())
        if self.state_constraint:
            cfg_lines.extend(self.state_constraint.rstrip("\n").splitlines())
        if self.symmetry:
            cfg_lines.append("SYMMETRY Symmetry")
        cfg_lines.append("INVARIANT Inv0")
        cfg_path.write_text("\n".join(cfg_lines) + "\n")

        workdir = None if self.specdir == "" else self.specdir
        try:
            violated = runtlc_check_violated_invariants(
                spec_name,
                config=f"{spec_name}.cfg",
                tlc_workers=self.tlc_workers,
                cwd=workdir,
                java=self.java_exe,
                check_all_invariants=True,
                continue_on_violation=True,
                require_completion=False,
            )
            holds = "Inv0" not in violated
        except TLCError as exc:
            logging.warning(
                "Rejected initial-state predicate check expr=%s due to TLC error: %s",
                expr,
                exc,
            )
            self._log_tlc_error_trace(
                f"Initial-state predicate check for expr={expr}",
                exc,
            )
            holds = False

        if not holds:
            logging.info("Rejected clause that fails on initial states clause=%s", expr)

        self._initial_state_expr_cache[expr_hash] = holds
        return holds

    def check_invariants(self, invs, tlc_workers=6) -> List[str]:
        invs = [
            inv for inv in dict.fromkeys(invs) if inv not in self._invalidated_clauses
        ]
        if not invs:
            return []

        ta = time.time()
        module_lines = [
            "---- MODULE %s_InvCheck_%d ----" % (self.specname, self.seed),
            "EXTENDS %s" % self.specname,
            "",
        ]
        if self.model_consts:
            module_lines.extend(self.model_consts.rstrip("\n").splitlines())
            module_lines.append("")

        reserved_names = self._reserved_identifier_names()
        inv_name_to_expr: Dict[str, str] = {}
        for i, inv in enumerate(invs):
            expr = self._rename_conflicting_quantifier_vars(inv, reserved_names)
            name = "Inv%d" % i
            inv_name_to_expr[name] = expr
            self._append_operator_expr(module_lines, name, expr)
            module_lines.append("")

        module_lines.append("====")
        invcheck_tla = "\n".join(module_lines) + "\n"

        gen_tla_dir = self._conf.get_gen_tla_dir()
        spec_base_name = f"{self.specname}_InvCheck_{self.seed}"
        invcheck_spec_name = f"{self._conf.gen_tla_dir_name}/{spec_base_name}"
        invcheck_spec_filename = gen_tla_dir / spec_base_name
        invchecktlafile = f"{invcheck_spec_filename}.tla"
        with open(invchecktlafile, "w") as f:
            f.write(invcheck_tla)

        invcheck_cfg = "INIT Init\n"
        invcheck_cfg += "NEXT Next\n"
        invcheck_cfg += self.constants
        invcheck_cfg += "\n"
        invcheck_cfg += self.state_constraint
        invcheck_cfg += "\n"
        if self.symmetry:
            invcheck_cfg += "SYMMETRY Symmetry\n"

        for invi in range(len(invs)):
            sinv = "INVARIANT Inv" + str(invi)
            invcheck_cfg += sinv + "\n"

        invcheck_cfg_file = f"{invcheck_spec_filename}.cfg"
        invcheck_cfg_filename = f"{invcheck_spec_name}.cfg"

        with open(invcheck_cfg_file, "w") as f:
            f.write(invcheck_cfg)

        logging.info(
            "Checking %d candidate invariants in spec file '%s'"
            % (len(invs), invcheck_spec_name)
        )
        workdir = None if self.specdir == "" else self.specdir
        try:
            with self._timer("invariant_tlc_check_duration_secs"):
                violated_invs = runtlc_check_violated_invariants(
                    invcheck_spec_name,
                    config=invcheck_cfg_filename,
                    tlc_workers=self.tlc_workers,
                    cwd=workdir,
                    java=self.java_exe,
                    check_all_invariants=True,
                    continue_on_violation=True,
                    require_completion=True,
                )
        except TLCError as e:
            self._log_tlc_error_trace(
                f"Invariant check batch size={len(invs)}",
                e,
            )
            if len(invs) == 1:
                self._invalidated_clauses.add(invs[0])
                logging.warning(
                    "Skipping invariant that caused TLC error (%s): %s",
                    e,
                    invs[0][:120],
                )
                return []
            logging.warning(
                "TLC failed on batch of %d invariants (%s); splitting into halves",
                len(invs),
                e,
            )
            mid = len(invs) // 2
            return self.check_invariants(
                invs[:mid], tlc_workers=tlc_workers
            ) + self.check_invariants(invs[mid:], tlc_workers=tlc_workers)
        sat_exprs = [
            expr for name, expr in inv_name_to_expr.items() if name not in violated_invs
        ]
        self._record_finite_reachable_clause_results(
            inv_name_to_expr.values(),
            sat_exprs,
        )
        logging.info(
            f"Found {len(sat_exprs)} / {len(invs)} candidate invariants satisfied in {round(time.time()-ta,2)}s."
        )
        return sat_exprs

    def parse_cti_trace(self, lines, curr_line):
        trace_states = []
        trace_action_names = []

        while curr_line < len(lines):
            current_line = self._normalize_tlc_trace_line(lines[curr_line])
            if re.search("Model checking completed", current_line):
                break
            if re.search("Error: The behavior up to this point is", current_line):
                break
            if re.search("^State (.*)", current_line):
                res = re.match(
                    r".*State (.*)\: <([A-Za-z0-9_-]*) .*>", current_line
                )
                if res:
                    action_name = res.group(2)
                    trace_action_names.append(action_name)

                curr_cti_lines = []
                while curr_line < len(lines) and not self._normalize_tlc_trace_line(
                    lines[curr_line]
                ) == "":
                    curr_line += 1
                    if curr_line < len(lines):
                        line = self._normalize_tlc_trace_line(lines[curr_line])
                        if not line:
                            continue
                        if re.match(r"/\\\s*i3dpQueryStep\s*=", line):
                            continue
                        curr_cti_lines.append(line)

                curr_cti = " ".join(curr_cti_lines).strip()
                trace_states.append((curr_cti, curr_cti_lines))
            curr_line += 1

        if not trace_states:
            return (curr_line, set())
        if len(trace_states) == 1:
            state, state_lines = trace_states[0]
            action_name = trace_action_names[-1] if trace_action_names else None
            cti = CTI(
                cti_str=state,
                cti_lines=state_lines,
                action_name=action_name,
            )
            return (curr_line, {cti})

        pre_state, pre_lines = trace_states[-2]
        post_state, post_lines = trace_states[-1]
        action_name = trace_action_names[-1] if trace_action_names else None
        cti = CTI(
            cti_str=pre_state,
            cti_lines=pre_lines,
            post_cti_str=post_state,
            post_cti_lines=post_lines,
            action_name=action_name,
        )
        return (curr_line, {cti})

    @staticmethod
    def _normalize_tlc_trace_line(line: str) -> str:
        match = re.match(r"\[(?:stdout|stderr)\]\[[^\]]+\]\s?(.*)$", line)
        if match:
            return match.group(1)
        return line

    @staticmethod
    def _chunk_ctis_by_max_size(
        ctis: Sequence[CTI], max_ctis_per_chunk: int
    ) -> List[List[CTI]]:
        if not ctis:
            return []
        chunk_size = max(1, max_ctis_per_chunk)
        return [
            list(ctis[idx : idx + chunk_size])
            for idx in range(0, len(ctis), chunk_size)
        ]

    @staticmethod
    def _is_unexpected_continue_failure(err: TLCError) -> bool:
        return "unexpected exception" in str(err).lower()

    def _run_with_continue_fallback(
        self,
        scope_label: str,
        continue_state_attr: str,
        run_once: Callable[[bool], Set[CTI]],
    ) -> Set[CTI]:
        should_try_continue = getattr(self, continue_state_attr)
        if should_try_continue:
            try:
                return run_once(True)
            except TLCError as err:
                if not self._is_unexpected_continue_failure(err):
                    raise
                self._log_tlc_error_trace(f"{scope_label} with -continue", err)
                setattr(self, continue_state_attr, False)
                logging.warning(
                    "%s with -continue hit TLC internal error; retrying without -continue.",
                    scope_label,
                )
        return run_once(False)

    def parse_ctis(self, lines):
        all_ctis = set()
        curr_line = 0
        while curr_line < len(lines):
            current_line = self._normalize_tlc_trace_line(lines[curr_line])
            if re.search("Error: The behavior up to this point is", current_line):
                curr_line += 1
                curr_line, trace_ctis = self.parse_cti_trace(lines, curr_line)
                all_ctis = all_ctis.union(trace_ctis)
            elif re.search(
                r"Error: Invariant .* is violated by the initial state:",
                current_line,
            ):
                curr_line += 1
                curr_cti_lines = []
                while curr_line < len(lines) and self._normalize_tlc_trace_line(
                    lines[curr_line]
                ) != "":
                    curr_cti_lines.append(
                        self._normalize_tlc_trace_line(lines[curr_line])
                    )
                    curr_line += 1
                curr_cti = " ".join(curr_cti_lines).strip()
                if curr_cti:
                    all_ctis.add(CTI(cti_str=curr_cti, cti_lines=curr_cti_lines))
            curr_line += 1

        if all_ctis:
            return all_ctis

        has_completion = _has_completion_marker(lines)
        if not has_completion:
            raise TLCError(
                "TLC output missing both CTI marker and completion marker; "
                "output may be truncated or TLC failed silently.",
                tlc_output=lines,
            )
        return all_ctis

    def itf_json_val_to_tla_val(self, itfval):
        if isinstance(itfval, str):
            return itfval.replace("ModelValue_", "")
        if "#set" in itfval:
            return (
                "{"
                + ",".join(
                    sorted([self.itf_json_val_to_tla_val(v) for v in itfval["#set"]])
                )
                + "}"
            )
        if "#tup" in itfval:
            return (
                "<<"
                + ",".join([self.itf_json_val_to_tla_val(v) for v in itfval["#tup"]])
                + ">>"
            )
        return str(itfval)

    def itf_json_state_to_tla(self, svars, state):
        tla_state_form = ""
        for svar in svars:
            svar_line = f"/\\ {svar} = {self.itf_json_val_to_tla_val(state[svar])} "
            tla_state_form += svar_line
        return tla_state_form

    def _make_managed_tmpdir(self, prefix: str) -> str:
        """Allocate a TLC tmpdir under the benchmark-scoped tmp/ directory."""
        tmp_root = self._conf.get_tmp_dir()
        tmp_root.mkdir(parents=True, exist_ok=True)
        return tempfile.mkdtemp(prefix=prefix, dir=str(tmp_root))

    def generate_ctis_tlc_run_async(
        self,
        num_traces_per_worker: int,
        continue_on_violation: bool = False,
        *,
        base_clauses: Optional[Sequence[str]] = None,
        target_clauses: Optional[Sequence[str]] = None,
        module_tag: str = "CTIGen",
        init_name: str = "IndCand",
    ):
        ctiseed = random.randint(0, 10000)
        tag = random.randint(0, 10000)
        if base_clauses is None:
            base_clauses = [self.safety] + self._current_strengthening_clauses()
        if target_clauses is None:
            target_clauses = list(base_clauses)
        _, spec_rel_name, module_text = self._build_cti_query_module(
            module_tag,
            ctiseed,
            base_clauses,
            target_clauses,
        )

        gen_tla_dir = self._conf.get_gen_tla_dir()
        spec_base_name = spec_rel_name.split("/")[-1]
        indchecktlafile = gen_tla_dir / f"{spec_base_name}.tla"
        indchecktlafilename = f"{spec_rel_name}.tla"
        with open(indchecktlafile, "w") as f:
            f.write(module_text)

        indcheckcfgfile = gen_tla_dir / f"{spec_base_name}.cfg"
        indcheckcfgfilename = f"{spec_rel_name}.cfg"

        invcheck_tla_indcheck_cfg = f"INIT {init_name}\n"
        invcheck_tla_indcheck_cfg += "NEXT Next\n"
        invcheck_tla_indcheck_cfg += self.state_constraint
        invcheck_tla_indcheck_cfg += "\nINVARIANT InvStrengthened\n"
        invcheck_tla_indcheck_cfg += self.constants + "\n"

        with open(indcheckcfgfile, "w") as f:
            f.write(invcheck_tla_indcheck_cfg)

        metadir = self._conf.get_states_dir(f"indcheckrandom_{tag}")
        dirpath = self._make_managed_tmpdir("ctigen_")
        extra_tlc_args = []
        if self.simulate:
            extra_tlc_args.extend(["-simulate", f"num={num_traces_per_worker}"])
            extra_tlc_args.extend(
                ["-depth", str(self.simulate_depth), "-seed", str(ctiseed)]
            )
        cmd = build_tlc_command(
            self.java_exe,
            self._conf.tla2tools_jar_path,
            dirpath,
            metadir,
            1,
            "",
            self._conf,
            indcheckcfgfilename,
            indchecktlafilename,
            check_all_invariants=False,
            continue_on_violation=continue_on_violation,
            extra_jvm_args=["-Xss16M"],
            extra_tlc_args=extra_tlc_args,
        )
        log_tlc_command(cmd, cwd=self.specdir, context="cti generation")
        subproc = subprocess.Popen(
            cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=self.specdir
        )
        setattr(subproc, "_i3dp_tmpdir", dirpath)
        setattr(subproc, "_i3dp_cmd", cmd)
        setattr(subproc, "_i3dp_cwd", self.specdir)
        return subproc

    def generate_ctis_tlc_run_await(self, subproc, *, context: str = "cti generation"):
        try:
            lines, stderr_bytes = _read_tlc_output(subproc, context=context)
            stderr_out = stderr_bytes.decode(
                sys.stderr.encoding or "utf-8", errors="replace"
            )
            stderr_lines = stderr_out.splitlines()
            log_tlc_output_lines(stderr_lines=stderr_lines, context=context)
            tlc_out = "\n".join(lines)

            if "Error: Too many possible next states" in tlc_out:
                logging.error("TLC error: too many possible next states.")
                raise TLCError(
                    "TLC error: too many possible next states", tlc_output=lines
                )

            if not lines and _is_metadir_collision(stderr_out):
                retry_cmd = list(getattr(subproc, "_i3dp_cmd", []))
                retry_cwd = getattr(subproc, "_i3dp_cwd", self.specdir)
                if "-metadir" in retry_cmd:
                    retry_cmd[retry_cmd.index("-metadir") + 1] = str(
                        self._conf.get_states_dir(
                            f"retry_{context.replace(' ', '_')}_{random.randint(0,1000000)}"
                        )
                    )
                logging.warning(
                    "TLC metadir collision in %s; retrying once with a fresh metadir.",
                    context,
                )
                log_tlc_command(retry_cmd, cwd=retry_cwd, context=f"{context} retry")
                retry_proc = subprocess.Popen(
                    retry_cmd,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    cwd=retry_cwd,
                )
                setattr(
                    retry_proc, "_i3dp_tmpdir", getattr(subproc, "_i3dp_tmpdir", "")
                )
                setattr(retry_proc, "_i3dp_cmd", retry_cmd)
                setattr(retry_proc, "_i3dp_cwd", retry_cwd)
                subproc = retry_proc
                lines, stderr_bytes = _read_tlc_output(
                    subproc, context=f"{context} retry"
                )
                stderr_out = stderr_bytes.decode(
                    sys.stderr.encoding or "utf-8", errors="replace"
                )
                stderr_lines = stderr_out.splitlines()
                log_tlc_output_lines(
                    stderr_lines=stderr_lines, context=f"{context} retry"
                )
                tlc_out = "\n".join(lines)
                if "Error: Too many possible next states" in tlc_out:
                    logging.error("TLC error: too many possible next states.")
                    raise TLCError(
                        "TLC error: too many possible next states", tlc_output=lines
                    )

            if not lines and stderr_out.strip():
                logging.error("TLC produced no output. stderr: %s", stderr_out.strip())
                raise TLCError(
                    f"TLC failed to start: {stderr_out.strip()}",
                    tlc_output=stderr_out.splitlines(),
                )

            parsed_ctis = self.parse_ctis(lines)
            outcome = classify_tlc_outcome(
                subproc.returncode,
                lines,
                stderr_lines,
                mode="cti_generation",
                parsed_cti_count=len(parsed_ctis),
                require_completion=not self.simulate,
            )
            logging.debug(
                "CTI TLC outcome exit=%s accepted=%s completion=%s inv=%s deadlock=%s assumption=%s assert=%s parsed_ctis=%d",
                outcome.exit_code,
                outcome.accepted,
                outcome.has_completion_marker,
                outcome.has_invariant_violation,
                outcome.has_deadlock,
                outcome.has_assumption_false,
                outcome.has_assert_failure,
                len(parsed_ctis),
            )
            if not outcome.accepted:
                raise TLCError(
                    outcome.reason or "TLC CTI generation rejected by outcome policy",
                    tlc_output=lines + stderr_lines,
                )
            return parsed_ctis
        finally:
            shutil.rmtree(getattr(subproc, "_i3dp_tmpdir", ""), ignore_errors=True)

    def _generate_ctis_impl(self):
        all_ctis = set()
        with self._timer("ctigen_duration_secs"):
            cti_worker_procs = 4 if self.simulate else 1
            num_traces_per_tlc_instance = max(
                1,
                (self.num_simulate_traces + cti_worker_procs - 1) // cti_worker_procs,
            )

            def _run_once(continue_on_violation: bool) -> Set[CTI]:
                subprocs = [
                    self.generate_ctis_tlc_run_async(
                        num_traces_per_tlc_instance,
                        continue_on_violation=continue_on_violation,
                    )
                    for _ in range(cti_worker_procs)
                ]
                parsed_ctis: Set[CTI] = set()
                for subproc in subprocs:
                    parsed_ctis |= self.generate_ctis_tlc_run_await(subproc)
                    if len(parsed_ctis) >= self.MAX_NUM_CTIS_PER_ROUND:
                        break
                return parsed_ctis

            all_ctis = self._run_with_continue_fallback(
                "CTI generation",
                "_cti_continue_supported",
                _run_once,
            )

        return all_ctis

    def generate_ctis(
        self,
        *,
        base_clauses: Optional[Sequence[str]] = None,
        target_clauses: Optional[Sequence[str]] = None,
        module_tag: str = "CTIGen",
        init_name: str = "FramePred",
    ):
        original_async = self.generate_ctis_tlc_run_async
        if (
            base_clauses is not None
            or target_clauses is not None
            or module_tag != "CTIGen"
            or init_name != "FramePred"
        ):

            def _custom_async(
                num_traces_per_worker: int, continue_on_violation: bool = False
            ):
                return original_async(
                    num_traces_per_worker,
                    continue_on_violation=continue_on_violation,
                    base_clauses=base_clauses,
                    target_clauses=target_clauses,
                    module_tag=module_tag,
                    init_name=init_name,
                )

            self.generate_ctis_tlc_run_async = _custom_async  # type: ignore[method-assign]
        try:
            ctis = self._generate_ctis_impl()
        finally:
            self.generate_ctis_tlc_run_async = original_async
        if self._legacy_api_mode and isinstance(ctis, set):
            return sorted(ctis)
        return ctis

    def _spawn_query_tlc_run_async(
        self,
        num_traces_per_worker: int,
        *,
        spec_rel_name: str,
        module_text: str,
        init_name: str,
        next_name: str,
        invariant_name: str,
        depth: int,
        continue_on_violation: bool = False,
        context: str = "ic3 query",
    ):
        tag = random.randint(0, 10000)
        ctiseed = random.randint(0, 10000)
        _, _, query_cfg_name, query_tla_name = self._write_ic3_query_files(
            spec_rel_name=spec_rel_name,
            module_text=module_text,
            init_name=init_name,
            next_name=next_name,
            invariant_name=invariant_name,
        )

        metadir = self._conf.get_states_dir(f"indcheckrandom_{tag}")
        dirpath = self._make_managed_tmpdir("ic3query_")
        extra_tlc_args = []
        if self.simulate:
            extra_tlc_args.extend(["-simulate", f"num={num_traces_per_worker}"])
            extra_tlc_args.extend(["-depth", str(depth), "-seed", str(ctiseed)])
        # IC3 query modules define exactly one invariant. Enabling
        # -checkAllInvariants suppresses the witness trace that parse_ctis()
        # relies on, which can make frontier/predecessor queries look empty.
        cmd = build_tlc_command(
            self.java_exe,
            self._conf.tla2tools_jar_path,
            dirpath,
            metadir,
            self.tlc_workers,
            "",
            self._conf,
            query_cfg_name,
            query_tla_name,
            check_all_invariants=False,
            continue_on_violation=continue_on_violation,
            extra_jvm_args=["-Xss16M"],
            extra_tlc_args=extra_tlc_args,
        )
        log_tlc_command(cmd, cwd=self.specdir, context=context)
        proc = subprocess.Popen(
            cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=self.specdir
        )
        setattr(proc, "_i3dp_tmpdir", dirpath)
        setattr(proc, "_i3dp_cmd", cmd)
        setattr(proc, "_i3dp_cwd", self.specdir)
        return proc

    def _write_ic3_query_files(
        self,
        *,
        spec_rel_name: str,
        module_text: str,
        init_name: str,
        next_name: str,
        invariant_name: str,
    ) -> Tuple[Path, Path, str, str]:
        gen_tla_dir = self._conf.get_gen_tla_dir()
        spec_base_name = spec_rel_name.split("/")[-1]
        query_tla_file = gen_tla_dir / f"{spec_base_name}.tla"
        query_tla_name = f"{spec_rel_name}.tla"
        query_tla_file.write_text(module_text, encoding="utf-8")

        query_cfg_file = gen_tla_dir / f"{spec_base_name}.cfg"
        query_cfg_name = f"{spec_rel_name}.cfg"
        query_cfg_lines = [f"INIT {init_name}", f"NEXT {next_name}"]
        if self.state_constraint:
            query_cfg_lines.extend(self.state_constraint.rstrip("\n").splitlines())
        query_cfg_lines.append(f"INVARIANT {invariant_name}")
        if self.constants:
            query_cfg_lines.extend(self.constants.rstrip("\n").splitlines())
        query_cfg_file.write_text("\n".join(query_cfg_lines) + "\n", encoding="utf-8")
        return query_tla_file, query_cfg_file, query_cfg_name, query_tla_name

    def _run_apalache_query_ctis(
        self,
        module_tag: str,
        *,
        base_pred: str,
        bad_pred: str,
        clause_pred: Optional[str] = None,
        target_inv_expr: Optional[str] = None,
        next_expr: str = "Next",
        require_one_step_transition: bool = False,
    ) -> Set[CTI]:
        apalache_base_pred = self._apalache_base_pred(base_pred)
        apalache_base_module = self._ensure_apalache_base_module()
        query_seed = random.randint(0, 10000)
        _, spec_rel_name, module_text = self._build_ic3_query_module(
            module_tag,
            query_seed,
            base_pred=apalache_base_pred,
            bad_pred=bad_pred,
            clause_pred=clause_pred,
            target_inv_expr=target_inv_expr,
            next_expr=next_expr,
            require_one_step_transition=require_one_step_transition,
            include_model_consts=True,
            extends_module_name=apalache_base_module,
        )
        query_tla_file, query_cfg_file, _, _ = self._write_ic3_query_files(
            spec_rel_name=spec_rel_name,
            module_text=module_text,
            init_name="QueryInit",
            next_name="QueryNext",
            invariant_name="TargetInv",
        )
        return run_apalache_query(
            specdir=self.specdir,
            module_path=query_tla_file,
            cfg_path=query_cfg_file,
            init_name="QueryInit",
            next_name="QueryNext",
            invariant_name="TargetInv",
            out_dir=Path(self.specdir) / "_apalache-out",
            apalache_heap_gb=self.apalache_heap_gb,
        )

    def _run_ic3_query_ctis(
        self,
        module_tag: str,
        *,
        base_pred: str,
        bad_pred: str,
        clause_pred: Optional[str] = None,
        target_inv_expr: Optional[str] = None,
        next_expr: str = "Next",
        depth: int = 1,
        trace_budget: Optional[int] = None,
        collect_all_runs: bool = False,
        require_one_step_transition: bool = False,
        force_single_run: bool = False,
        allow_continue: bool = True,
    ) -> Set[CTI]:
        with self._timer("ctigen_duration_secs"):
            query_seed = random.randint(0, 10000)
            _, spec_rel_name, module_text = self._build_ic3_query_module(
                module_tag,
                query_seed,
                base_pred=base_pred,
                bad_pred=bad_pred,
                clause_pred=clause_pred,
                target_inv_expr=target_inv_expr,
                next_expr=next_expr,
                require_one_step_transition=require_one_step_transition,
            )
            query_proc = self._spawn_query_tlc_run_async(
                1,
                spec_rel_name=spec_rel_name,
                module_text=module_text,
                init_name="QueryInit",
                next_name="QueryNext",
                invariant_name="TargetInv",
                depth=depth,
                continue_on_violation=allow_continue,
                context=module_tag,
            )
            parsed_ctis = self.generate_ctis_tlc_run_await(query_proc, context=module_tag)
        return parsed_ctis if collect_all_runs else parsed_ctis

    def _run_ic3_query(
        self,
        module_tag: str,
        *,
        base_pred: str,
        bad_pred: str,
        clause_pred: Optional[str] = None,
        target_inv_expr: Optional[str] = None,
        next_expr: str = "Next",
        depth: int = 1,
        trace_budget: Optional[int] = None,
        require_one_step_transition: bool = False,
        force_single_run: bool = False,
    ) -> Optional[CTI]:
        parsed_ctis = self._run_ic3_query_ctis(
            module_tag,
            base_pred=base_pred,
            bad_pred=bad_pred,
            clause_pred=clause_pred,
            target_inv_expr=target_inv_expr,
            next_expr=next_expr,
            depth=depth,
            require_one_step_transition=require_one_step_transition,
            allow_continue=False,
        )
        return sorted(parsed_ctis)[0] if parsed_ctis else None

    def _find_final_inductive_counterexample(
        self, base_expr: str, target_expr: str
    ) -> Optional[CTI]:
        logging.info("[IC3 final]  Inv /\\ Next => Inv?  (exact consecution check)")
        self.exact_query_count += 1
        with self._timer("exact_query_duration_secs"):
            if self.use_apalache:
                ctis = self._run_apalache_query_ctis(
                    "FinalExactInductiveApalache",
                    base_pred=base_expr,
                    bad_pred=self._negate_expr(target_expr),
                    target_inv_expr=target_expr,
                    require_one_step_transition=True,
                )
                return sorted(ctis)[0] if ctis else None
            return self._run_ic3_query(
                "FinalExactInductive",
                base_pred=base_expr,
                bad_pred=self._negate_expr(target_expr),
                target_inv_expr=target_expr,
                depth=1,
                require_one_step_transition=True,
            )

    def _write_ind_inv(self):
        """Compatibility hook for older workflow tests."""
        return None

    def make_indquickcheck_tla_spec(self, spec_name, sat_exprs_group, orig_k_ctis):
        local_names = [f"Inv{i}" for i in range(len(sat_exprs_group))]
        cti_state_vars = []
        set_as_fun_helpers = extract_set_as_fun_helpers(
            [
                expr
                for cti in orig_k_ctis
                for expr in (cti.getCTIStateString(), cti.getPostStateString())
            ]
        )
        if orig_k_ctis:
            sample_cti = next(iter(orig_k_ctis))
            for cti_line in getattr(sample_cti, "cti_lines", []):
                line = cti_line.strip()
                if line.startswith("/\\"):
                    line = line[2:].strip()
                if "=" not in line:
                    continue
                var_name = line.split("=", 1)[0].strip()
                if var_name and var_name not in cti_state_vars:
                    cti_state_vars.append(var_name)

        invcheck_tla_indcheck = "---- MODULE %s ----\n" % spec_name
        invcheck_tla_indcheck += "EXTENDS %s,Naturals,TLC\n\n" % self.specname
        invcheck_tla_indcheck += self.model_consts + "\n"
        missing_set_as_fun_helpers = [
            helper_name
            for helper_name in set_as_fun_helpers
            if not self._spec_defines_operator(helper_name)
        ]
        if missing_set_as_fun_helpers:
            helper_defs = render_set_as_fun_helper_defs(missing_set_as_fun_helpers)
            invcheck_tla_indcheck += "\n".join(helper_defs) + "\n\n"

        for invname in local_names:
            invcheck_tla_indcheck += "VARIABLE %s_val\n" % invname
        invcheck_tla_indcheck += "VARIABLE ctiId\n"
        invcheck_tla_indcheck += "\n"

        for invname, invexp in zip(local_names, sat_exprs_group):
            formatted_invexp = self._format_definition_expr(invexp)
            invcheck_tla_indcheck += "%s ==%s\n" % (invname, formatted_invexp)
        invcheck_tla_indcheck += "\n"

        kCTIprop = "kCTIs"
        invcheck_tla_indcheck += "%s == \n" % kCTIprop
        for cti in orig_k_ctis:
            invcheck_tla_indcheck += "\t\\/ " + cti.getCTIStateString() + "\n"
            invcheck_tla_indcheck += "\t   " + '/\\ ctiId = "%d"\n' % (hash(cti))
        invcheck_tla_indcheck += "\n"

        invcheck_tla_indcheck += "\nInvVals ==\n\t    /\\ TRUE\n"
        for invname in local_names:
            invcheck_tla_indcheck += "\t   " + "/\\ %s_val = %s\n" % (invname, invname)
        invcheck_tla_indcheck += "\n"

        invcheck_tla_indcheck += (
            "CTICheckInit ==\n    /\\ %s\n    /\\ InvVals\n" % kCTIprop
        )
        invcheck_tla_indcheck += "\nCTICheckNext ==\n"
        if self._spec_defines_operator("NextUnchanged"):
            invcheck_tla_indcheck += "    /\\ NextUnchanged\n"
        elif cti_state_vars:
            invcheck_tla_indcheck += "    /\\ UNCHANGED <<%s>>\n" % ", ".join(
                cti_state_vars
            )
        else:
            invcheck_tla_indcheck += (
                "    /\\ UNCHANGED %s\n" % self._extract_state_tuple_expr()
            )
        invcheck_tla_indcheck += "    /\\ UNCHANGED ctiId\n"
        for invname in local_names:
            invcheck_tla_indcheck += "    /\\ UNCHANGED %s_val\n" % invname
        invcheck_tla_indcheck += "===="
        return invcheck_tla_indcheck

    def make_ctiquickcheck_cfg(self):
        invcheck_tla_indcheck_cfg = "INIT CTICheckInit\nNEXT CTICheckNext\n"
        invcheck_tla_indcheck_cfg += self.constants + "\n"
        return invcheck_tla_indcheck_cfg

    @staticmethod
    def _replace_identifier(text: str, old: str, new: str) -> str:
        return re.sub(r"\b" + re.escape(old) + r"\b", new, text)

    @staticmethod
    def _read_quantifier_binder(
        text: str, start: int
    ) -> Tuple[str, Optional[str], str, int]:
        idx = start
        while idx < len(text) and text[idx].isspace():
            idx += 1
        quant_start = idx

        quantifier = None
        for token in ("\\forall", "\\exists", "\\A", "\\E"):
            if text.startswith(token, idx):
                token_end = idx + len(token)
                if token_end < len(text) and text[token_end].isspace():
                    quantifier = token
                    idx = token_end
                    break
        if quantifier is None:
            return "", None, "", start

        while idx < len(text) and text[idx].isspace():
            idx += 1

        binder_start = idx
        depth = {k: 0 for k in "([{"}
        closes = {")": "(", "]": "[", "}": "{"}
        while idx < len(text):
            ch = text[idx]
            if ch in depth:
                depth[ch] += 1
            elif ch in closes:
                opener = closes[ch]
                if depth[opener] > 0:
                    depth[opener] -= 1
            elif ch == ":" and all(v == 0 for v in depth.values()):
                return (
                    text[start:quant_start],
                    quantifier,
                    text[binder_start:idx],
                    idx + 1,
                )
            idx += 1

        return text[start:quant_start], quantifier, text[binder_start:], len(text)

    @staticmethod
    def _find_next_quantifier_start(text: str, start: int) -> Optional[int]:
        for idx in range(max(start, 0), len(text)):
            for token in ("\\forall", "\\exists", "\\A", "\\E"):
                if not text.startswith(token, idx):
                    continue
                token_end = idx + len(token)
                if token_end >= len(text) or not text[token_end].isspace():
                    continue
                if idx > 0 and (text[idx - 1].isalnum() or text[idx - 1] == "_"):
                    continue
                return idx
        return None

    @staticmethod
    def _split_quantifier_binder_pieces(binder: str) -> List[str]:
        pieces: List[str] = []
        depth = {k: 0 for k in "([{"}
        closes = {")": "(", "]": "[", "}": "{"}
        start = 0
        for idx, ch in enumerate(binder):
            if ch in depth:
                depth[ch] += 1
            elif ch in closes:
                opener = closes[ch]
                if depth[opener] > 0:
                    depth[opener] -= 1
            elif ch == "," and all(v == 0 for v in depth.values()):
                pieces.append(binder[start:idx].strip())
                start = idx + 1
        tail = binder[start:].strip()
        if tail:
            pieces.append(tail)
        return pieces

    @staticmethod
    def _parse_quantifier_binder_piece(piece: str) -> Tuple[List[str], Optional[str]]:
        in_marker = " \\in "
        marker_idx = piece.find(in_marker)
        if marker_idx < 0:
            return re.findall(r"[A-Za-z_][A-Za-z0-9_]*", piece), None
        lhs = piece[:marker_idx].strip()
        rhs = piece[marker_idx + len(in_marker) :].strip()
        return re.findall(r"[A-Za-z_][A-Za-z0-9_]*", lhs), rhs or None

    @staticmethod
    def _choose_fresh_quantifier_name(used_names: Set[str]) -> str:
        base_names = [
            "i",
            "j",
            "k",
            "m",
            "n",
            "p",
            "q",
            "r",
            "s",
            "t",
            "u",
            "v",
            "w",
            "x",
            "y",
            "z",
        ]
        for base in base_names:
            if base not in used_names:
                return base
        suffix = 0
        while True:
            for base in base_names:
                candidate = f"{base}{suffix}"
                if candidate not in used_names:
                    return candidate
            suffix += 1

    def _reserved_identifier_names(self) -> Set[str]:
        identifier_names: Set[str] = set()
        for chunk in (self.constants, self.model_consts):
            if not chunk:
                continue
            identifier_names.update(
                re.findall(r"\b([a-zA-Z_][a-zA-Z0-9_]*)\b", str(chunk))
            )
        if not identifier_names:
            spec_config_file = (
                os.path.join(self.specdir, self.specname) + ".config.json"
            )
            try:
                with open(spec_config_file) as fcfg:
                    spec_config = json.load(fcfg)
                for key in ("constants", "model_consts"):
                    value = spec_config.get(key, "")
                    if isinstance(value, list):
                        chunk = "\n".join(value)
                    else:
                        chunk = str(value)
                    identifier_names.update(
                        re.findall(r"\b([a-zA-Z_][a-zA-Z0-9_]*)\b", chunk)
                    )
            except (json.JSONDecodeError, IOError, KeyError) as e:
                logging.warning(f"Failed to read constants from config: {e}")
        identifier_names -= {"CONSTANT", "CONSTANTS", "TRUE", "FALSE"}
        return identifier_names

    def _rename_conflicting_quantifier_vars(
        self, clause: str, constant_names: Set[str]
    ) -> str:
        if not clause or not constant_names:
            return clause

        used_names = set(re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\b", clause)) | set(
            constant_names
        )
        renamed_clause = clause
        cursor = 0

        while True:
            quantifier_start = self._find_next_quantifier_start(renamed_clause, cursor)
            if quantifier_start is None:
                break

            _, quantifier, binder_raw, body_start = self._read_quantifier_binder(
                renamed_clause, quantifier_start
            )
            if quantifier is None:
                break

            rewritten_pieces: List[str] = []
            active_renames: Dict[str, str] = {}
            for raw_piece in self._split_quantifier_binder_pieces(binder_raw):
                piece = raw_piece
                for old_name, new_name in active_renames.items():
                    piece = self._replace_identifier(piece, old_name, new_name)

                vars_found, domain = self._parse_quantifier_binder_piece(piece)
                for var_name in vars_found:
                    if var_name not in constant_names:
                        continue
                    fresh_name = self._choose_fresh_quantifier_name(used_names)
                    used_names.add(fresh_name)
                    active_renames[var_name] = fresh_name
                    piece = self._replace_identifier(piece, var_name, fresh_name)

                rewritten_pieces.append(piece)

            renamed_clause = (
                renamed_clause[:quantifier_start]
                + f"{quantifier} "
                + ", ".join(rewritten_pieces)
                + " :"
                + renamed_clause[body_start:]
            )
            for old_name, new_name in active_renames.items():
                renamed_clause = renamed_clause[:body_start] + self._replace_identifier(
                    renamed_clause[body_start:], old_name, new_name
                )
            cursor = body_start

        return renamed_clause

    def generate_invs_llm(self, ctis, max_invs=0):
        constant_names = self._reserved_identifier_names()

        if isinstance(ctis, Sequence) and not isinstance(ctis, (str, bytes)):
            ordered_ctis = list(ctis)
        else:
            ordered_ctis = sorted(ctis)

        self.llm_call_count += 1
        existing_clauses = self._normalize_clauses(
            list(self._retained_llm_clauses)
            + [clause for _, clause in self.strengthening_conjuncts]
        )
        known_false_clauses = self._prioritize_recent_clauses(
            self._finite_reachable_clause_memory.recent_false_clauses,
            self._finite_reachable_clause_memory.false_clauses,
        )
        known_false_counterexamples = self._known_false_counterexamples_for_prompt(
            known_false_clauses
        )
        known_true_clauses = self._prioritize_recent_clauses(
            self._finite_reachable_clause_memory.recent_true_clauses,
            self._finite_reachable_clause_memory.true_clauses,
            excluded_clauses=set(existing_clauses) | set(known_false_clauses),
        )
        with self._timer("llm_call_duration_secs"):
            result = generate_invs_with_llm(
                spec_name=self.specname,
                spec_dir=self.specdir,
                model_name=self.llm_model_name,
                ctis=ordered_ctis,
                existing_clauses=existing_clauses,
                known_true_clauses=known_true_clauses,
                known_false_clauses=known_false_clauses,
                known_false_counterexamples=known_false_counterexamples,
                max_invs=max_invs,
                log_quant_templates=not self._quant_templates_logged,
            )
        self._quant_templates_logged = True

        if constant_names:
            renamed_invs = set()
            renamed_symb_strs = []
            for inv in result["raw_invs"]:
                renamed_inv = self._rename_conflicting_quantifier_vars(
                    inv, constant_names
                )
                renamed_invs.add(renamed_inv)
                renamed_symb_strs.append(renamed_inv)
            result["raw_invs"] = renamed_invs
            result["pred_invs"] = renamed_symb_strs

        gen_forms = []
        for inv in result["raw_invs"]:
            gen = self._try_strip_clause_antecedent(inv)
            if (
                gen is not None
                and gen != inv
                and gen not in self._invalidated_clauses
                and gen not in self._retained_llm_clauses
            ):
                gen_forms.append(gen)
        if gen_forms:
            logging.info(
                "[Generalize] Adding %d antecedent-stripped forms before syntax check",
                len(gen_forms),
            )
            result["raw_invs"] = set(result["raw_invs"]) | set(gen_forms)
            result["pred_invs"] = list(dict.fromkeys(result["pred_invs"] + gen_forms))

        with self._timer("syntax_filter_duration_secs"):
            valid_invs = self._syntax_filter_invs(list(result["raw_invs"]))
        result["raw_invs"] = valid_invs
        result["pred_invs"] = [inv for inv in result["pred_invs"] if inv in valid_invs]
        return result

    # Patterns that are syntactically valid TLA+ but cause TLC evaluation failures.
    # SANY does not type-check these, so they must be rejected before reaching TLC.
    _TLC_UNEVALUABLE_PATTERNS = [
        # CHOOSE over infinite sets: TLC cannot enumerate Nat or Int.
        re.compile(r"CHOOSE\s+\w+\s*\\in\s+Nat\b"),
        re.compile(r"CHOOSE\s+\w+\s*\\in\s+Int\b"),
        # Quantifier (\E/\A) used as arithmetic operand: e.g. "1 + \E t \in S : e"
        # or "4 * (\E t \in S : P)".  The quantifier yields a boolean, not a number,
        # so TLC raises "expected a boolean value, but did not find one".
        re.compile(r"[+\-\*]\s*\(?\s*\\[AE]\b"),
    ]

    def _try_strip_clause_antecedent(self, clause: str) -> Optional[str]:
        """For `\\A bindings : antecedent => consequent`, return `\\A bindings : consequent`.
        Returns None if the clause has no outermost implication or does not start with \\A."""
        s = clause.strip()
        if not s.startswith(r"\A "):
            return None
        # Find the first `:` at bracket depth 0 (quantifier binding colon).
        depth = 0
        colon_pos = -1
        for i, ch in enumerate(s):
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
            elif ch == ":" and depth == 0:
                colon_pos = i
                break
        if colon_pos < 0:
            return None
        prefix = s[: colon_pos + 1]  # e.g. `\A s \in Server :`
        body = s[colon_pos + 1 :].lstrip()
        # Find the outermost `=>` in body at depth 0.
        depth = 0
        arrow_pos = -1
        i = 0
        while i < len(body) - 1:
            ch = body[i]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
            elif body[i : i + 2] == "=>" and depth == 0:
                arrow_pos = i
                break
            i += 1
        if arrow_pos < 0:
            return None
        consequent = body[arrow_pos + 2 :].strip()
        if not consequent or consequent == "TRUE":
            return None
        return f"{prefix} {consequent}"

    def _syntax_filter_invs(self, invs):
        if not invs:
            return set()
        jar = self._conf.tla2tools_jar_path
        if not jar.exists():
            return set(invs)
        valid_invs = set()
        invalid_invs = []
        # Pre-filter invariants with TLC-unevaluable patterns (e.g. CHOOSE over Nat/Int)
        pre_filtered = []
        for inv in invs:
            matched = next(
                (p for p in self._TLC_UNEVALUABLE_PATTERNS if p.search(inv)), None
            )
            if matched:
                inv_display = inv.replace("\\", "\\\\")
                print(f"  [SyntaxCheck] FAIL: {inv_display}")
                print(f"               -> TLC cannot evaluate CHOOSE over infinite set (Nat/Int)")
                invalid_invs.append((inv, f"CHOOSE over infinite set: {matched.pattern}"))
            else:
                pre_filtered.append(inv)
        invs = pre_filtered
        tmpdir = Path(tempfile.mkdtemp(prefix="sany_check_"))
        # Write failed invariants to file for analysis (persistent, in project root)
        fail_file = Path.cwd() / "syntax_error.log"
        try:
            for f in os.listdir(self.specdir):
                if f.endswith(".tla"):
                    shutil.copy2(os.path.join(self.specdir, f), tmpdir)
            for i, inv in enumerate(invs):
                spec_name = f"_SyntaxCheck_{i}"
                spec_path = tmpdir / f"{spec_name}.tla"
                with open(spec_path, "w") as f:
                    f.write(
                        f"---- MODULE {spec_name} ----\n"
                        f"EXTENDS {self.specname}\n\n"
                        f"__Inv == {inv}\n\n====\n"
                    )
                cmd = [
                    self.java_exe,
                    "-cp",
                    str(jar),
                    "tla2sany.SANY",
                    f"{spec_name}.tla",
                ]
                try:
                    p = subprocess.run(
                        cmd, cwd=tmpdir, capture_output=True, text=True, timeout=30
                    )
                    out = (p.stdout or "") + (p.stderr or "")
                    inv_display = inv.replace("\\", "\\\\")
                    has_sany_error = any(
                        marker in out
                        for marker in (
                            "***Parse Error***",
                            "Fatal errors while parsing TLA+ spec",
                            "Semantic errors:\n\n*** Errors:",
                        )
                    )
                    if p.returncode == 0 and not has_sany_error:
                        valid_invs.add(inv)
                        print(f"  [SyntaxCheck] PASS: {inv_display}")
                    else:
                        invalid_invs.append((inv, out))
                        err_lines = [
                            l for l in out.split("\n") if "error" in l.lower()
                        ][:2]
                        err_msg = err_lines[0] if err_lines else "unknown error"
                        print(f"  [SyntaxCheck] FAIL: {inv_display}")
                        print(f"               -> {err_msg}")
                except Exception as e:
                    inv_display = inv.replace("\\", "\\\\")
                    invalid_invs.append((inv, str(e)))
                    print(f"  [SyntaxCheck] EXCEPTION: {inv_display}")
                    print(f"               -> {e}")
            # Write failed invariants to file only when there are failures
            if invalid_invs:
                try:
                    with open(fail_file, "a") as f:
                        f.write(f"# === Run at {datetime.now().isoformat()} ===\n")
                        for inv, out in invalid_invs:
                            f.write(f"{inv}\n")
                            err_lines = [
                                l for l in out.split("\n") if "error" in l.lower()
                            ][:3]
                            for err in err_lines:
                                f.write(f"# {err}\n")
                            f.write("# ===\n\n")
                    print(f"  Failed invariants appended to: {fail_file}")
                except Exception as e:
                    print(f"  ERROR writing failed invariants file: {e}")
            return valid_invs
        finally:
            shutil.rmtree(tmpdir, ignore_errors=True)

    def _gen_and_check(self, orig_k_ctis, max_invs, tlc_workers):
        with self._timer("invcheck_duration_secs"):
            all_invs = self.generate_invs_llm(orig_k_ctis, max_invs)
            invs = sorted(list(all_invs["raw_invs"]))
            sat = (
                sorted(self.check_invariants(invs, tlc_workers=tlc_workers))
                if invs
                else []
            )

        if invs:
            logging.info(
                f"  Generated invariants ({len(invs)}): {invs[:5]}{'...' if len(invs) > 5 else ''}"
            )
            logging.info(
                f"  Satisfied invariants ({len(sat)}): {sat[:10]}{'...' if len(sat) > 10 else ''}"
            )

        if self._invalidated_clauses:
            sat = [clause for clause in sat if clause not in self._invalidated_clauses]

        return invs, sat

    def _load_chunk_json(self, js, ci, stdout, stderr):
        """Load and parse a CTI quick-check JSON file."""
        if not js.exists():
            logging.warning(
                "chunk %d: JSON file missing: %s\nTLC stdout: %s\nTLC stderr: %s",
                ci,
                js,
                stdout.decode(errors="replace"),
                stderr.decode(errors="replace"),
            )
            return None, True
        file_size = js.stat().st_size
        if file_size == 0:
            logging.warning(
                "chunk %d: JSON file empty (0 bytes): %s\nTLC stdout: %s\nTLC stderr: %s",
                ci,
                js,
                stdout.decode(errors="replace"),
                stderr.decode(errors="replace"),
            )
            return None, True
        with open(js) as f:
            raw = f.read()
        try:
            return json.loads(raw), False
        except json.JSONDecodeError as e:
            logging.warning(
                "chunk %d: JSON parse error: %s\nFile size: %d, content[:500]: %r\n"
                "TLC stdout: %s\nTLC stderr: %s",
                ci,
                e,
                file_size,
                raw[:500],
                stdout.decode(errors="replace"),
                stderr.decode(errors="replace"),
            )
            return None, True

    def _cti_elim_map_run_chunk(self, sat_group, cti_chunk, call_id, ci):
        """Run one CTI quick-check chunk sequentially and return raw outputs."""
        gen_tla_dir = self._conf.get_gen_tla_dir()
        spec_name = f"{self.specname}_chunk{ci}_{call_id}_IndQuickCheck"
        spec_str = self.make_indquickcheck_tla_spec(spec_name, sat_group, cti_chunk)
        tlafile = gen_tla_dir / f"{spec_name}.tla"
        with open(tlafile, "w") as f:
            f.write(spec_str)
        cfgfile = gen_tla_dir / f"{self.specname}_chunk{ci}_{call_id}_CTIQuickCheck.cfg"
        cfgname = f"{self._conf.gen_tla_dir_name}/{self.specname}_chunk{ci}_{call_id}_CTIQuickCheck.cfg"
        with open(cfgfile, "w") as f:
            f.write(self.make_ctiquickcheck_cfg())

        rel_json_name = f"cti_quick_check_chunk{ci}_{call_id}.json"
        rel_json = f"{self._conf.states_dir_name}/{rel_json_name}"
        json_path = self._conf.get_states_dir() / rel_json_name
        if json_path.exists():
            try:
                json_path.unlink()
            except OSError as e:
                logging.warning("Failed to remove stale JSON file %s: %s", json_path, e)

        metadir = self._conf.get_states_dir(
            f"ctiquick_{self.specname}_chunk{ci}_{call_id}"
        )
        dirpath = self._make_managed_tmpdir("ctiquick_")
        cmd = build_tlc_command(
            self.java_exe,
            self._conf.tla2tools_jar_path,
            dirpath,
            metadir,
            self.tlc_workers,
            "",
            self._conf,
            cfgname,
            f"{self._conf.gen_tla_dir_name}/{spec_name}.tla",
            check_all_invariants=True,
            continue_on_violation=True,
            extra_jvm_args=["-Xss16M"],
            extra_tlc_args=["-dump", "json", rel_json],
        )

        stdout_lines, stderr, exit_code = _run_tlc_subprocess_with_dfid_fallback(
            cmd, self.specdir, "cti quick-check"
        )
        stdout = "\n".join(stdout_lines).encode(sys.stdout.encoding or "utf-8")
        stderr_lines = stderr.decode(
            sys.stderr.encoding or "utf-8", errors="replace"
        ).splitlines()

        outcome = classify_tlc_outcome(
            exit_code,
            stdout_lines,
            stderr_lines,
            mode="invariant_check",
        )
        if not outcome.accepted:
            raise TLCError(
                f"CTI quick-check failed: {outcome.reason}",
                tlc_output=stdout_lines,
            )
        return stdout, stderr

    def _cti_elim_map(self, sat_invs, sat_group, cti_chunks, valid_cti_ids: Set[str]):
        call_id = self._cti_elim_call_counter
        self._cti_elim_call_counter += 1
        states_dir = self._conf.get_states_dir()
        states_dir.mkdir(parents=True, exist_ok=True)
        local_names = [f"Inv{i}" for i in range(len(sat_group))]
        out: Dict[str, set] = {inv: set() for inv in sat_invs}
        had_failures = False
        skipped_foreign_ids = 0
        observed_cti_ids: Set[str] = set()
        for ci, cti_chunk in enumerate(cti_chunks):
            stdout, stderr = self._cti_elim_map_run_chunk(
                sat_group, cti_chunk, call_id, ci
            )
            js = states_dir / f"cti_quick_check_chunk{ci}_{call_id}.json"
            json_data, chunk_failed = self._load_chunk_json(js, ci, stdout, stderr)
            if chunk_failed:
                had_failures = True
                continue
            try:
                for st in json_data["states"]:
                    v = st["val"]
                    h = str(v["ctiId"])
                    if h not in valid_cti_ids:
                        skipped_foreign_ids += 1
                        continue
                    observed_cti_ids.add(h)
                    for local_name, expr in zip(local_names, sat_group):
                        if not v[local_name + "_val"]:
                            out[expr].add(h)
            except (KeyError, IndexError, TypeError) as e:
                logging.warning("chunk %d: unexpected JSON structure: %s", ci, e)
                had_failures = True
        if skipped_foreign_ids:
            logging.warning(
                "Skipped %d CTI quick-check states with unknown ctiId "
                "(likely stale or unrelated JSON content).",
                skipped_foreign_ids,
            )
        missing_cti_ids = valid_cti_ids - observed_cti_ids
        if missing_cti_ids:
            logging.warning(
                "CTI quick-check omitted %d of %d requested state(s); "
                "coverage results are incomplete.",
                len(missing_cti_ids),
                len(valid_cti_ids),
            )
            had_failures = True
        return out, had_failures

    def _compute_cti_elims_with_status(self, sat_invs, orig_k_ctis):
        MAXG = 1000
        ordered_ctis = sorted(orig_k_ctis)
        valid_cti_ids = {str(hash(cti)) for cti in ordered_ctis}
        max_ctis_per_chunk = self._max_ctis_per_chunk

        while True:
            cti_chunks = self._chunk_ctis_by_max_size(ordered_ctis, max_ctis_per_chunk)
            res = {inv: set() for inv in sat_invs}
            had_failures = False
            curr = 0
            while curr < len(sat_invs):
                grp = sat_invs[curr : curr + MAXG]
                m, map_failed = self._cti_elim_map(
                    sat_invs, grp, cti_chunks, valid_cti_ids
                )
                for k in m:
                    res[k] |= m[k]
                had_failures = had_failures or map_failed
                curr += MAXG

            if not had_failures:
                return res, True
            if max_ctis_per_chunk == 1:
                logging.warning(
                    "CTI elimination results may be incomplete after retries down to single-CTI chunks."
                )
                return res, False

            next_chunk_size = max(1, max_ctis_per_chunk // 2)
            logging.warning(
                "CTI quick-check failed with max_ctis_per_chunk=%d; retrying with %d.",
                max_ctis_per_chunk,
                next_chunk_size,
            )
            max_ctis_per_chunk = next_chunk_size

    def _compute_cti_elims(self, sat_invs, orig_k_ctis):
        res, _ = self._compute_cti_elims_with_status(sat_invs, orig_k_ctis)
        return res

    def _score_candidates(
        self, sat_invs: Sequence[str], elim_map: Dict[str, Set[str]]
    ) -> List[CandidateScore]:
        scored: List[CandidateScore] = []
        for clause in sat_invs:
            covered = frozenset(elim_map.get(clause, set()))
            if not covered:
                continue
            scored.append(
                CandidateScore(
                    clause=clause,
                    covered_cti_ids=covered,
                )
            )
        return scored

    @staticmethod
    def _clause_sort_bias(clause: str) -> Tuple[int, int, int]:
        quantified_rank = 0 if ("\\A" in clause or "\\E" in clause) else 1
        exact_map_penalty = 1 if (":>" in clause or "@@" in clause) else 0
        exact_state_penalty = 1 if clause.lstrip().startswith("~(") else 0
        return quantified_rank, exact_map_penalty, exact_state_penalty

    def _pick_candidate_scores(
        self,
        scores: Sequence[CandidateScore],
        eliminated_ctis: Set[str],
        target_level: Optional[int] = None,
        required_cti_ids: Optional[Set[str]] = None,
        priority_cti_ids: Optional[Sequence[str]] = None,
        max_candidates: Optional[int] = None,
    ) -> Tuple[List[CandidateScore], Set[str], int]:
        chosen: List[CandidateScore] = []
        eliminated_now = 0
        covered = set(eliminated_ctis)
        priority_rank = (
            {cti_id: idx for idx, cti_id in enumerate(priority_cti_ids)}
            if priority_cti_ids is not None
            else {}
        )
        while True:
            pool = sorted(
                [score for score in scores if score not in chosen],
                key=lambda score: (
                    min(
                        (
                            priority_rank[cti_id]
                            for cti_id in set(score.covered_cti_ids) - covered
                            if cti_id in priority_rank
                        ),
                        default=len(priority_rank),
                    ),
                    -len(set(score.covered_cti_ids) - covered),
                    self._clause_order_key(score.clause),
                    self._clause_sort_bias(score.clause),
                ),
            )
            if not pool:
                break
            best: Optional[CandidateScore] = None
            new_ids: Set[str] = set()
            new_required_ids: Set[str] = set()
            remaining_required_ids = (
                set(required_cti_ids) - covered
                if required_cti_ids is not None
                else None
            )
            for candidate in pool:
                candidate_new_ids = set(candidate.covered_cti_ids) - covered
                if not candidate_new_ids:
                    break
                if remaining_required_ids is not None:
                    candidate_required_ids = candidate_new_ids & remaining_required_ids
                    if not candidate_required_ids:
                        continue
                else:
                    candidate_required_ids = candidate_new_ids
                if (
                    target_level is not None
                    and not self._is_clause_admissible_to_frame(
                        target_level, candidate.clause
                    )
                ):
                    continue
                best = candidate
                new_ids = candidate_new_ids
                new_required_ids = candidate_required_ids
                break
            if best is None:
                break
            chosen.append(best)
            covered |= new_ids
            eliminated_now += len(new_required_ids)
            if max_candidates is not None and len(chosen) >= max_candidates:
                break
            if remaining_required_ids is not None and not (
                set(required_cti_ids) - covered
            ):
                break
        return chosen, covered, eliminated_now

    def _pick_full_budget_admissible_candidate(
        self,
        scores: Sequence[CandidateScore],
        eliminated_ctis: Set[str],
        target_level: int,
        required_cti_ids: Optional[Set[str]] = None,
        priority_cti_ids: Optional[Sequence[str]] = None,
    ) -> Optional[CandidateScore]:
        remaining_scores = list(scores)
        while remaining_scores:
            chosen, _, _ = self._pick_candidate_scores(
                remaining_scores,
                eliminated_ctis,
                target_level=target_level,
                required_cti_ids=required_cti_ids,
                priority_cti_ids=priority_cti_ids,
                max_candidates=1,
            )
            if not chosen:
                return None
            candidate = chosen[0]
            if self._is_clause_admissible_to_frame(
                target_level,
                candidate.clause,
            ):
                return candidate
            remaining_scores = [
                score for score in remaining_scores if score.clause != candidate.clause
            ]
        return None

    def _make_obligation(
        self,
        level: int,
        cti: CTI,
        parent_id: Optional[str] = None,
        origin: str = "frontier",
        diversification_pre_states: Sequence[str] = (),
        predecessor_checked: bool = False,
    ) -> ProofObligation:
        return ProofObligation(
            frame_level=level,
            pre_state=cti.getCTIStateString(),
            post_state=cti.getPostStateString(),
            action_name=cti.getActionName(),
            parent_id=parent_id,
            origin=origin,
            diversification_pre_states=tuple(dict.fromkeys(diversification_pre_states)),
            predecessor_checked=predecessor_checked,
        )

    def _filter_frame_excluded_ctis(
        self, level: int, ctis: Sequence[CTI], *, context: str
    ) -> List[CTI]:
        ordered_ctis = list(dict.fromkeys(ctis))
        if level <= 0 or not ordered_ctis:
            return ordered_ctis

        frame_clauses = list(self._frame_clauses(level))
        if not frame_clauses:
            return ordered_ctis

        elim_map = self._compute_clause_coverage_map(frame_clauses, ordered_ctis)
        excluded_ids = {
            cti_id for covered_ids in elim_map.values() for cti_id in covered_ids
        }
        if not excluded_ids:
            return ordered_ctis

        survivors = [cti for cti in ordered_ctis if str(hash(cti)) not in excluded_ids]
        logging.warning(
            "Discarded %d/%d %s witness(es) already excluded by frame %d clauses.",
            len(ordered_ctis) - len(survivors),
            len(ordered_ctis),
            context,
            level,
        )
        return survivors

    def _query_frontier_bad_successor_from_base(
        self,
        level: int,
        base_pred: str,
        *,
        module_tag: str,
        context: str,
    ) -> Optional[CTI]:
        if self.use_apalache:
            try:
                ctis = self._run_apalache_query_ctis(
                    f"{module_tag}Apalache",
                    base_pred=base_pred,
                    bad_pred=self._negate_expr(self.safety),
                    require_one_step_transition=True,
                )
                filtered = self._filter_frame_excluded_ctis(
                    level,
                    sorted(ctis),
                    context=f"{context} apalache",
                )
                return filtered[0] if filtered else None
            except ApalacheError as exc:
                self._raise_apalache_query_failure(
                    f"{context.capitalize()} query level={level}",
                    exc,
                )
        cti = self._run_ic3_query(
            module_tag,
            base_pred=base_pred,
            bad_pred=self._negate_expr(self.safety),
            require_one_step_transition=True,
        )
        filtered = self._filter_frame_excluded_ctis(
            level, [cti] if cti is not None else [], context=context
        )
        return filtered[0] if filtered else None

    def query_frontier_bad_successor(self, level: int) -> Optional[CTI]:
        logging.info("[IC3 frontier]  F[%d] /\\ Next => Safety?", level)
        return self._query_frontier_bad_successor_from_base(
            level,
            self._frame_base_expr(level),
            module_tag=f"FrontierL{level}",
            context="frontier",
        )

    def query_frontier_bad_successors(self, level: int) -> Set[CTI]:
        self.frontier_query_count += 1
        with self._timer("frontier_query_duration_secs"):
            ctis = self._run_ic3_query_ctis(
                f"FrontierL{level}",
                base_pred=self._frame_base_expr(level),
                bad_pred=self._negate_expr(self.safety),
                collect_all_runs=True,
                require_one_step_transition=True,
            )
        return set(ctis)

    def query_predecessor(self, level: int, cube_state: str) -> Optional[CTI]:
        if level <= 0 or not cube_state:
            return None
        self.predecessor_query_count += 1
        logging.info("[IC3 pred]  F[%d] /\\ Next => ~state?  level=%d", level - 1, level)
        if self.use_apalache:
            try:
                with self._timer("predecessor_query_duration_secs"):
                    ctis = self._run_apalache_query_ctis(
                        f"PredL{level}Apalache",
                        base_pred=self._frame_base_expr(level - 1),
                        bad_pred=cube_state,
                        require_one_step_transition=True,
                    )
                filtered = self._filter_frame_excluded_ctis(
                    level - 1,
                    sorted(ctis),
                    context="predecessor apalache",
                )
                logging.info(
                    "Predecessor Apalache query finished level=%d surviving_witnesses=%d",
                    level,
                    len(filtered),
                )
                return filtered[0] if filtered else None
            except ApalacheError as exc:
                self._raise_apalache_query_failure(
                    f"Predecessor query level={level}",
                    exc,
                )

        with self._timer("predecessor_query_duration_secs"):
            cti = self._run_ic3_query(
                f"PredL{level}",
                base_pred=self._frame_base_expr(level - 1),
                bad_pred=cube_state,
                require_one_step_transition=True,
            )
        filtered = self._filter_frame_excluded_ctis(
            level - 1, [cti] if cti is not None else [], context="predecessor"
        )
        return filtered[0] if filtered else None

    def _query_init_implies_clause_cti(self, level: int, clause: str) -> Optional[CTI]:
        """Return a CTI from Init that violates clause, or None if Init => clause holds."""
        if clause in self._init_cti_cache:
            return self._init_cti_cache[clause]
        logging.info(
            "[IC3 init] CHECK Init => clause level=%d clause=%s",
            level,
            self._clause_name(clause),
        )
        unchanged_expr = f"UNCHANGED {self._extract_state_tuple_expr()}"
        if self.use_apalache:
            try:
                with self._timer("clause_query_duration_secs"):
                    ctis = self._run_apalache_query_ctis(
                        f"ClauseL{level}InitCheckApalache",
                        base_pred="Init",
                        bad_pred=self._negate_expr(clause),
                        next_expr=unchanged_expr,
                        require_one_step_transition=True,
                    )
                if ctis:
                    logging.info(
                        "[IC3 init] FAIL violating init state level=%d clause=%s",
                        level,
                        self._clause_name(clause),
                    )
                    result: Optional[CTI] = sorted(ctis)[0]
                else:
                    logging.info(
                        "[IC3 init] PASS clause holds on init states level=%d clause=%s",
                        level,
                        self._clause_name(clause),
                    )
                    result = None
                self._init_cti_cache[clause] = result
                return result
            except ApalacheError as exc:
                self._raise_apalache_query_failure(
                    f"Clause init check level={level} clause={self._clause_name(clause)}",
                    exc,
                )
        if self._holds_on_initial_states(clause):
            logging.info(
                "[IC3 init] PASS clause holds on init states level=%d clause=%s",
                level,
                self._clause_name(clause),
            )
            self._init_cti_cache[clause] = None
            return None
        logging.info(
            "[IC3 init] FAIL violating init state level=%d clause=%s",
            level,
            self._clause_name(clause),
        )
        with self._timer("clause_query_duration_secs"):
            cti = self._run_ic3_query(
                f"ClauseL{level}InitCheck",
                base_pred="Init",
                bad_pred=self._negate_expr(clause),
                next_expr=unchanged_expr,
                trace_budget=None,
                require_one_step_transition=True,
            )
        self._init_cti_cache[clause] = cti
        return cti

    def query_clause_counterexample(
        self,
        level: int,
        clause: str,
        *,
        trace_budget: Optional[int] = None,
    ) -> Optional[CTI]:
        self.clause_query_count += 1
        if self.use_apalache:
            try:
                with self._timer("clause_query_duration_secs"):
                    ctis = self._run_apalache_query_ctis(
                        f"ClauseL{level}Apalache",
                        base_pred=self._frame_base_expr(level),
                        bad_pred=self._negate_expr(clause),
                                require_one_step_transition=True,
                    )
                filtered = self._filter_frame_excluded_ctis(
                    level,
                    sorted(ctis),
                    context="clause apalache",
                )
                return filtered[0] if filtered else None
            except ApalacheError as exc:
                self._raise_apalache_query_failure(
                    f"Clause query level={level} clause={self._clause_name(clause)}",
                    exc,
                )
        with self._timer("clause_query_duration_secs"):
            cti = self._run_ic3_query(
                f"ClauseL{level}",
                base_pred=self._frame_base_expr(level),
                bad_pred=self._negate_expr(clause),
                trace_budget=trace_budget,
                require_one_step_transition=True,
            )
        filtered = self._filter_frame_excluded_ctis(
            level, [cti] if cti is not None else [], context="clause"
        )
        if filtered:
            return filtered[0]
        return None

    def _clause_query_cache_key(
        self,
        level: int,
        clause: str,
    ) -> Tuple[int, Tuple[str, ...], str]:
        frame_key = ("Init",) if level <= 0 else self._frame_clauses(level)
        return (level, frame_key, clause)

    def _cached_clause_counterexample(
        self,
        level: int,
        clause: str,
        *,
        log_context: str = "IC3 admit",
        success_outcome: str = "admissible",
    ) -> Optional[CTI]:
        cache_key = self._clause_query_cache_key(level, clause)

        if cache_key in self._clause_query_cache:
            return self._clause_query_cache[cache_key]

        logging.info(
            "[%s] CHECK F[%d] /\\ Next => clause' clause=%s",
            log_context,
            level,
            self._clause_name(clause),
        )

        counterexample = self.query_clause_counterexample(
            level,
            clause,
        )
        self._clause_query_cache[cache_key] = counterexample
        if counterexample is not None:
            logging.info(
                "[%s] FAIL witness found F[%d] clause=%s",
                log_context,
                level,
                self._clause_name(clause),
            )
        else:
            logging.info(
                "[%s] PASS clause is %s F[%d] clause=%s",
                log_context,
                success_outcome,
                level,
                self._clause_name(clause),
            )
        return counterexample

    def _is_clause_admissible_to_frame(
        self,
        frame_level: int,
        clause: str,
        *,
        require_initial_state_check: bool = False,
    ) -> bool:
        # Textbook IC3 initiation check: Init => clause must hold.
        init_cti = self._query_init_implies_clause_cti(frame_level, clause)
        if init_cti is not None:
            return False
        if require_initial_state_check and not self._holds_on_initial_states(clause):
            return False
        self.relative_checks += 1
        counterexample = self._cached_clause_counterexample(
            frame_level,
            clause,
        )
        admissible = counterexample is None
        if not admissible:
            logging.info(
                "Rejected clause admission clause=%s frame=%d pre=%s post=%s",
                clause,
                frame_level,
                (
                    counterexample.getCTIStateString()
                    if counterexample is not None
                    else ""
                ),
                (
                    counterexample.getPostStateString()
                    if counterexample is not None
                    else ""
                ),
            )
        return admissible

    def _obligation_id(self, obligation: ProofObligation) -> str:
        return f"L{obligation.frame_level}:{hash(obligation.pre_state)}"

    def _state_shape(self, state: str) -> Tuple[str, ...]:
        shape: List[str] = []
        for line in self._state_string_to_lines(state):
            literal = line[2:].strip()
            if not literal:
                continue
            for separator in ("=", "\\in", "#", "<=", ">=", "<", ">"):
                if separator in literal:
                    shape.append(literal.split(separator, 1)[0].strip())
                    break
            else:
                shape.append(literal)
        return tuple(sorted(dict.fromkeys(shape)))

    def _obligation_family_key(
        self, obligation: ProofObligation
    ) -> Tuple[int, Optional[str], Tuple[str, ...]]:
        return (
            obligation.frame_level,
            obligation.action_name,
            self._state_shape(obligation.post_state),
        )

    def _record_obligation_attempt(
        self, obligation: ProofObligation
    ) -> ObligationTriggerState:
        obligation_id = self._obligation_id(obligation)
        attempts = self._obligation_attempt_counts.get(obligation_id, 0) + 1
        self._obligation_attempt_counts[obligation_id] = attempts

        family_key = self._obligation_family_key(obligation)
        family_attempts = self._obligation_family_attempt_counts.get(family_key, 0) + 1
        self._obligation_family_attempt_counts[family_key] = family_attempts
        family_pre_states = self._obligation_family_pre_states.setdefault(
            family_key, set()
        )
        family_pre_states.add(obligation.pre_state)
        return ObligationTriggerState(
            attempts=attempts,
            family_attempts=family_attempts,
        )

    def _obligation_to_cti(self, obligation: ProofObligation) -> CTI:
        return CTI(
            cti_str=obligation.pre_state,
            cti_lines=self._state_string_to_lines(obligation.pre_state),
            action_name=obligation.action_name,
        )

    def _normalize_obligation_pool(
        self,
        obligations: ProofObligation | Sequence[ProofObligation],
        pending: Optional[Sequence[ProofObligation]] = None,
    ) -> List[ProofObligation]:
        if isinstance(obligations, ProofObligation):
            raw_pool = [obligations, *(pending or ())]
        else:
            raw_pool = list(obligations)

        ordered: List[ProofObligation] = []
        seen: Set[str] = set()
        for obligation in raw_pool:
            obligation_id = self._obligation_id(obligation)
            if obligation_id in seen:
                continue
            seen.add(obligation_id)
            ordered.append(obligation)
        return ordered

    def _obligation_pool_pre_states(
        self, obligations: Sequence[ProofObligation]
    ) -> Tuple[str, ...]:
        return tuple(
            dict.fromkeys(
                obligation.pre_state for obligation in obligations if obligation.pre_state
            )
        )

    @staticmethod
    def _prompt_cti_key(obligation: ProofObligation) -> Tuple[int, str, str]:
        return (
            obligation.frame_level,
            obligation.pre_state,
            obligation.post_state,
        )

    @staticmethod
    def _prompt_cti_log_id(key: Tuple[int, str, str]) -> str:
        payload = "\0".join((str(key[0]), key[1], key[2])).encode("utf-8")
        return hashlib.sha256(payload).hexdigest()[:12]

    def _select_prompt_obligations(
        self,
        obligations: Sequence[ProofObligation],
        *,
        limit: int = DEFAULT_PROMPT_CTI_LIMIT,
    ) -> List[ProofObligation]:
        """Select a deterministic, fair CTI working set for the next LLM prompt."""
        obligation_pool = self._normalize_obligation_pool(obligations)
        if not obligation_pool or limit <= 0:
            return []

        indexed_pool = list(enumerate(obligation_pool))
        keys_by_position = {
            position: self._prompt_cti_key(obligation)
            for position, obligation in indexed_pool
        }
        new_keys = {
            key
            for key in keys_by_position.values()
            if key not in self._prompt_cti_known_keys
        }

        if len(obligation_pool) <= limit:
            selected = indexed_pool
        else:
            anchor = indexed_pool[0]
            ranked_tail = sorted(
                indexed_pool[1:],
                key=lambda item: (
                    0 if keys_by_position[item[0]] in new_keys else 1,
                    self._prompt_cti_display_counts.get(keys_by_position[item[0]], 0),
                    item[0],
                ),
            )
            selected = [anchor, *ranked_tail[: limit - 1]]

        self._prompt_cti_known_keys.update(keys_by_position.values())
        selected_details = []
        for position, _ in selected:
            key = keys_by_position[position]
            previous_count = self._prompt_cti_display_counts.get(key, 0)
            self._prompt_cti_display_counts[key] = previous_count + 1
            if position == 0:
                reason = "current"
            elif key in new_keys:
                reason = "new"
            else:
                reason = f"shown={previous_count}"
            selected_details.append(
                f"{position}:{self._prompt_cti_log_id(key)}:{reason}"
            )

        logging.info(
            "Prompt CTI selection pool=%d limit=%d selected=[%s] unseen=%d",
            len(obligation_pool),
            limit,
            ", ".join(selected_details),
            sum(
                1
                for key in keys_by_position.values()
                if self._prompt_cti_display_counts.get(key, 0) == 0
            ),
        )
        return [obligation for _, obligation in selected]

    def _require_same_frame_obligation_pool(
        self, obligations: Sequence[ProofObligation]
    ) -> Optional[int]:
        levels = {obligation.frame_level for obligation in obligations}
        if not levels:
            return None
        if len(levels) != 1:
            raise ValueError(
                "Expected obligations from a single frame level, got "
                + ", ".join(str(level) for level in sorted(levels))
            )
        return next(iter(levels))

    def _enqueue_pending_obligation(
        self,
        pending_by_level: Dict[int, List[ProofObligation]],
        obligation_ids_by_level: Dict[int, Set[str]],
        obligation: ProofObligation,
        *,
        front: bool = False,
    ) -> bool:
        level = obligation.frame_level
        obligation_id = self._obligation_id(obligation)
        level_ids = obligation_ids_by_level[level]
        if obligation_id in level_ids:
            return False
        if front:
            pending_by_level[level].insert(0, obligation)
        else:
            pending_by_level[level].append(obligation)
        level_ids.add(obligation_id)
        return True

    def _replace_pending_level(
        self,
        pending_by_level: Dict[int, List[ProofObligation]],
        obligation_ids_by_level: Dict[int, Set[str]],
        level: int,
        obligations: Sequence[ProofObligation],
    ) -> None:
        normalized = self._normalize_obligation_pool(obligations)
        if normalized:
            pending_by_level[level] = normalized
            obligation_ids_by_level[level] = {
                self._obligation_id(obligation) for obligation in normalized
            }
            return
        pending_by_level.pop(level, None)
        obligation_ids_by_level.pop(level, None)

    def _pop_pending_obligation(
        self,
        pending_by_level: Dict[int, List[ProofObligation]],
        obligation_ids_by_level: Dict[int, Set[str]],
    ) -> Optional[ProofObligation]:
        nonempty_levels = [
            level for level, obligations in pending_by_level.items() if obligations
        ]
        if not nonempty_levels:
            return None
        level = min(nonempty_levels)
        obligation = pending_by_level[level].pop(0)
        level_ids = obligation_ids_by_level[level]
        level_ids.discard(self._obligation_id(obligation))
        if not pending_by_level[level]:
            pending_by_level.pop(level, None)
            obligation_ids_by_level.pop(level, None)
        return obligation

    def _same_frame_pending_pool(
        self,
        current: ProofObligation,
        pending_by_level: Dict[int, List[ProofObligation]],
    ) -> List[ProofObligation]:
        return self._normalize_obligation_pool(
            [current, *pending_by_level.get(current.frame_level, [])]
        )

    def _pending_obligation_count(
        self,
        pending_by_level: Dict[int, List[ProofObligation]],
        current: Optional[ProofObligation] = None,
    ) -> int:
        total = sum(len(obligations) for obligations in pending_by_level.values())
        if current is not None:
            total += 1
        return total

    def _pending_bucket_sizes(
        self, pending_by_level: Dict[int, List[ProofObligation]]
    ) -> Dict[int, int]:
        return {
            level: len(obligations)
            for level, obligations in sorted(pending_by_level.items())
            if obligations
        }

    def _compute_clause_coverage(
        self, clause: str, state_ctis: Sequence[CTI]
    ) -> Set[str]:
        if not state_ctis:
            return set()
        return self._compute_clause_coverage_map([clause], state_ctis).get(
            clause, set()
        )

    def _compute_clause_coverage_map(
        self, clauses: Sequence[str], state_ctis: Sequence[CTI]
    ) -> Dict[str, Set[str]]:
        ordered_clauses = list(dict.fromkeys(clauses))
        if not ordered_clauses:
            return {}
        if not state_ctis:
            return {clause: set() for clause in ordered_clauses}

        cti_by_id: Dict[str, CTI] = {}
        ordered_ids: List[str] = []
        for cti in state_ctis:
            cti_id = str(hash(cti))
            if cti_id in cti_by_id:
                continue
            cti_by_id[cti_id] = cti
            ordered_ids.append(cti_id)

        requested_ids = set(ordered_ids)
        clauses_to_compute: List[str] = []
        cti_ids_to_compute: Set[str] = set()
        for clause in ordered_clauses:
            evaluated_ids = self._clause_coverage_evaluated.get(clause, set())
            missing_ids = requested_ids - evaluated_ids
            if not missing_ids:
                continue
            clauses_to_compute.append(clause)
            cti_ids_to_compute.update(missing_ids)

        if clauses_to_compute and cti_ids_to_compute:
            uncached_ctis = [
                cti_by_id[cti_id]
                for cti_id in ordered_ids
                if cti_id in cti_ids_to_compute
            ]
            compute_cti_elims = getattr(self, "_compute_cti_elims")
            is_default_elim_impl = (
                getattr(compute_cti_elims, "__self__", None) is self
                and getattr(compute_cti_elims, "__func__", None)
                is InductiveInvGen._compute_cti_elims
            )
            if is_default_elim_impl:
                computed_map, complete = self._compute_cti_elims_with_status(
                    clauses_to_compute,
                    uncached_ctis,
                )
            else:
                computed_map = compute_cti_elims(clauses_to_compute, uncached_ctis)
                complete = False
            for clause in clauses_to_compute:
                hits = self._clause_coverage_hits.setdefault(clause, set())
                hits.update(computed_map.get(clause, set()))
                if complete:
                    evaluated_ids = self._clause_coverage_evaluated.setdefault(
                        clause, set()
                    )
                    evaluated_ids.update(cti_ids_to_compute)

        return {
            clause: set(self._clause_coverage_hits.get(clause, set())) & requested_ids
            for clause in ordered_clauses
        }

    def _score_obligation_pool(
        self,
        obligations: ProofObligation | Sequence[ProofObligation],
        pending: Optional[Sequence[ProofObligation]] = None,
        *,
        require_current_coverage: bool = False,
    ) -> Tuple[List[CandidateScore], Dict[str, ProofObligation], List[str], List[str]]:
        scoring_pool = self._normalize_obligation_pool(obligations, pending)
        if not scoring_pool:
            return [], {}, [], []
        self._require_same_frame_obligation_pool(scoring_pool)

        cti_lookup = {
            str(hash(self._obligation_to_cti(item))): item for item in scoring_pool
        }
        prompt_obligations = self._select_prompt_obligations(scoring_pool)
        prompt_ctis = [self._obligation_to_cti(item) for item in prompt_obligations]
        scoring_ctis = [self._obligation_to_cti(item) for item in cti_lookup.values()]
        retained_before = set(self._retained_llm_clauses)
        invs, sat = self._gen_and_check(prompt_ctis, 0, self.tlc_workers)
        self.all_checked_invs |= set(invs)
        self.all_sat_invs |= set(sat)
        self._retained_llm_clauses.update(sat)
        new_sat = [clause for clause in sat if clause not in retained_before]
        priority_cti_ids = list(cti_lookup.keys())
        if not sat:
            return [], cti_lookup, priority_cti_ids, new_sat
        with self._timer("ctielimcheck_duration_secs"):
            elim_map = self._compute_clause_coverage_map(sat, scoring_ctis)
        scores = self._score_candidates(sat, elim_map)
        if require_current_coverage:
            current_id = str(hash(self._obligation_to_cti(scoring_pool[0])))
            scores = [
                score for score in scores if current_id in score.covered_cti_ids
            ]
        return scores, cti_lookup, priority_cti_ids, new_sat

    def _score_clause_pool_for_obligations(
        self,
        obligations: ProofObligation | Sequence[ProofObligation],
        clauses: Sequence[str],
        *,
        require_current_coverage: bool = False,
    ) -> Tuple[List[CandidateScore], Dict[str, ProofObligation], List[str]]:
        scoring_pool = self._normalize_obligation_pool(obligations)
        if not clauses or not scoring_pool:
            return [], {}, []
        self._require_same_frame_obligation_pool(scoring_pool)

        filtered_clauses = [
            clause
            for clause in dict.fromkeys(clauses)
            if clause not in self._invalidated_clauses
        ]
        if not filtered_clauses:
            return [], {}, []

        cti_lookup = {
            str(hash(self._obligation_to_cti(item))): item for item in scoring_pool
        }
        scoring_ctis = [self._obligation_to_cti(item) for item in cti_lookup.values()]
        priority_cti_ids = list(cti_lookup.keys())

        with self._timer("ctielimcheck_duration_secs"):
            elim_map = self._compute_clause_coverage_map(filtered_clauses, scoring_ctis)

        scores = self._score_candidates(filtered_clauses, elim_map)
        if require_current_coverage:
            current_id = str(hash(self._obligation_to_cti(scoring_pool[0])))
            scores = [
                score for score in scores if current_id in score.covered_cti_ids
            ]
        return scores, cti_lookup, priority_cti_ids

    def _score_retained_clause_pool(
        self,
        obligations: ProofObligation | Sequence[ProofObligation],
        pending: Optional[Sequence[ProofObligation]] = None,
        *,
        require_current_coverage: bool = False,
    ) -> Tuple[List[CandidateScore], Dict[str, ProofObligation], List[str]]:
        return self._score_clause_pool_for_obligations(
            self._normalize_obligation_pool(obligations, pending),
            sorted(self._retained_llm_clauses),
            require_current_coverage=require_current_coverage,
        )

    def _existing_clause_pool(self) -> List[str]:
        clauses = set(self._retained_llm_clauses)
        clauses.update(clause for _, clause in self.strengthening_conjuncts)
        for frame in self.frames[1:]:
            clauses.update(frame.clauses)
        return sorted(
            clause
            for clause in clauses
            if clause not in self._invalidated_clauses and clause != self.safety
        )

    def _score_clause_pool_for_obligation(
        self,
        obligation: ProofObligation,
        pending: Sequence[ProofObligation],
        clauses: Sequence[str],
        *,
        require_current_coverage: bool = True,
    ) -> Tuple[List[CandidateScore], Dict[str, ProofObligation], List[str]]:
        return self._score_clause_pool_for_obligations(
            self._normalize_obligation_pool(obligation, pending),
            clauses,
            require_current_coverage=require_current_coverage,
        )

    def _learn_clause_for_obligation(
        self,
        obligation: ProofObligation,
        pending: Sequence[ProofObligation],
    ) -> Tuple[Optional[str], Set[str]]:
        return self._learn_clause_for_obligations(
            self._normalize_obligation_pool(obligation, pending)
        )

    def _clause_changes_frames_up_to_level(self, level: int, clause: str) -> bool:
        return any(
            clause not in self._frame_clauses(frame_level)
            for frame_level in range(1, min(level, len(self.frames) - 1) + 1)
        )

    def _pick_best_admissible_candidate(
        self,
        scores: Sequence[CandidateScore],
        target_level: int,
        *,
        insertion_level: Optional[int] = None,
    ) -> Optional[CandidateScore]:
        for candidate in sorted(
            scores,
            key=lambda score: (
                -len(score.covered_cti_ids),
                len(score.clause),
                score.clause,
                self._clause_sort_bias(score.clause),
            ),
        ):
            if self._is_clause_admissible_to_frame(target_level, candidate.clause):
                if (
                    insertion_level is not None
                    and not self._clause_changes_frames_up_to_level(
                        insertion_level, candidate.clause
                    )
                ):
                    continue
                return candidate
        return None

    def _learn_clause_for_obligations(
        self,
        obligations: Sequence[ProofObligation],
        *,
        llm_rounds: int = 1,
    ) -> Tuple[Optional[str], Set[str]]:
        obligation_pool = self._normalize_obligation_pool(obligations)
        if not obligation_pool:
            return None, set()
        pool_level = self._require_same_frame_obligation_pool(obligation_pool)

        admission_level = max(obligation_pool[0].frame_level - 1, 0)
        existing_scores, _, _ = self._score_clause_pool_for_obligations(
            obligation_pool,
            self._existing_clause_pool(),
        )
        candidate = self._pick_best_admissible_candidate(
            existing_scores,
            admission_level,
        )
        if candidate is not None:
            logging.info(
                "Using existing clause pool for obligation level=%d unsolved=%d clause=%s",
                pool_level,
                len(obligation_pool),
                self._clause_name(candidate.clause),
            )
            return candidate.clause, set(candidate.covered_cti_ids)
        for round_idx in range(llm_rounds):
            logging.info(
                "Existing clause pool found no admissible clause level=%d unsolved=%d; starting LLM round %d/%d",
                pool_level,
                len(obligation_pool),
                round_idx + 1,
                llm_rounds,
            )
            scores, _, _, _ = self._score_obligation_pool(obligation_pool)
            candidate = self._pick_best_admissible_candidate(
                scores,
                admission_level,
            )
            if candidate is not None:
                return candidate.clause, set(candidate.covered_cti_ids)
        logging.info(
            "LLM rounds found no admissible clause level=%d unsolved=%d rounds=%d",
            pool_level,
            len(obligation_pool),
            llm_rounds,
        )
        return None, set()

    def _learn_clause_for_push_failure(
        self, obligation: ProofObligation
    ) -> Tuple[Optional[str], Set[str]]:
        obligation_pool = [obligation]
        admission_level = max(obligation.frame_level - 1, 0)
        existing_scores, _, _ = self._score_clause_pool_for_obligations(
            obligation_pool,
            self._existing_clause_pool(),
        )
        candidate = self._pick_best_admissible_candidate(
            existing_scores,
            admission_level,
            insertion_level=obligation.frame_level,
        )
        if candidate is not None:
            logging.info(
                "Using existing clause pool for push failure level=%d clause=%s",
                obligation.frame_level,
                self._clause_name(candidate.clause),
            )
            return candidate.clause, set(candidate.covered_cti_ids)
        logging.info(
            "Existing clause pool found no admissible local blocker for push failure level=%d; starting LLM round",
            obligation.frame_level,
        )
        try:
            self._score_obligation_pool(obligation_pool)
        except LLMReplayExhaustedError:
            logging.info(
                "LLM replay exhausted during optional push-failure repair level=%d; continuing without a new blocker",
                obligation.frame_level,
            )
            return None, set()
        retained_scores, _, _ = self._score_retained_clause_pool(obligation_pool)
        candidate = self._pick_best_admissible_candidate(
            retained_scores,
            admission_level,
            insertion_level=obligation.frame_level,
        )
        if candidate is not None:
            return candidate.clause, set(candidate.covered_cti_ids)
        logging.info(
            "LLM round found no admissible local blocker for push failure level=%d",
            obligation.frame_level,
        )
        return None, set()

    def _should_retry_unsolved_obligation(self, obligation: ProofObligation) -> bool:
        obligation_id = self._obligation_id(obligation)
        retry_count = self._obligation_retry_counts.get(obligation_id, 0)
        if retry_count >= self._max_obligation_retries:
            logging.error(
                "Obligation exceeded max retries=%d level=%d pre=%s",
                self._max_obligation_retries,
                obligation.frame_level,
                obligation.pre_state,
            )
            return False
        self._obligation_retry_counts[obligation_id] = retry_count + 1
        logging.info(
            "Retrying obligation level=%d pre=%s attempt=%d/%d",
            obligation.frame_level,
            obligation.pre_state,
            retry_count + 1,
            self._max_obligation_retries,
        )
        return True

    def _record_frontier_witness(self, level: int, cti: CTI) -> None:
        pre_state = cti.getCTIStateString()
        if pre_state:
            self._frontier_seen_pre_states[level].add(pre_state)

    def _query_expanded_frontier_witness(self, level: int) -> Optional[CTI]:
        excluded_states = sorted(self._frontier_seen_pre_states.get(level, set()))
        exclusion_clauses = [
            self._negate_expr(self._state_string_to_expr(state))
            for state in excluded_states
        ]
        if not exclusion_clauses:
            return None
        return self._query_frontier_bad_successor_from_base(
            level,
            self._conjunction_expr([self._frame_base_expr(level), *exclusion_clauses]),
            module_tag=f"FrontierL{level}Expanded",
            context="expanded frontier",
        )

    def _aggregate_blocker_for_obligations(
        self, obligations: Sequence[ProofObligation]
    ) -> Optional[str]:
        pre_states = self._obligation_pool_pre_states(obligations)
        if not pre_states:
            return None
        return self._conjunction_expr(
            [self._negate_expr(self._state_string_to_expr(state)) for state in pre_states]
        )

    def _solve_obligations(self, obligations: Sequence[ProofObligation]) -> bool:
        seeds = self._normalize_obligation_pool(obligations)
        if not seeds:
            return True

        pending_by_level: Dict[int, List[ProofObligation]] = defaultdict(list)
        obligation_ids_by_level: Dict[int, Set[str]] = defaultdict(set)
        for obligation in seeds:
            self._enqueue_pending_obligation(
                pending_by_level,
                obligation_ids_by_level,
                obligation,
            )
        self.cumulative_total_ctis += len(seeds)

        while True:
            current = self._pop_pending_obligation(
                pending_by_level,
                obligation_ids_by_level,
            )
            if current is None:
                return True

            if current.frame_level == 0:
                logging.info(
                    "Encountered level-0 proof obligation pre=%s",
                    current.pre_state,
                )
                return False

            self._record_obligation_attempt(current)
            if not current.predecessor_checked:
                predecessor_cti = self.query_predecessor(
                    current.frame_level,
                    current.pre_state,
                )
                if predecessor_cti is not None:
                    if current.frame_level == 1:
                        logging.error(
                            "Found F0 predecessor for obligation; protocol is not safe initial_pre=%s initial_post=%s bad_post=%s",
                            predecessor_cti.getCTIStateString(),
                            predecessor_cti.getPostStateString(),
                            current.post_state,
                        )
                        return False
                    predecessor_obligation = self._make_obligation(
                        current.frame_level - 1,
                        predecessor_cti,
                        parent_id=self._obligation_id(current),
                        origin=current.origin,
                    )
                    self._enqueue_pending_obligation(
                        pending_by_level,
                        obligation_ids_by_level,
                        current,
                        front=True,
                    )
                    inserted = self._enqueue_pending_obligation(
                        pending_by_level,
                        obligation_ids_by_level,
                        predecessor_obligation,
                        front=True,
                    )
                    if inserted:
                        self.cumulative_total_ctis += 1
                    logging.info(
                        "Queued predecessor obligation source_level=%d predecessor_level=%d inserted=%s current_pre=%s predecessor_pre=%s",
                        current.frame_level,
                        predecessor_obligation.frame_level,
                        inserted,
                        current.pre_state,
                        predecessor_obligation.pre_state,
                    )
                    continue
                current = replace(current, predecessor_checked=True)

            frame_pool = self._same_frame_pending_pool(current, pending_by_level)
            logging.info(
                "Solving obligation frame=%d bucket_size=%d total_pending=%d bucket_sizes=%s pre_states=%s",
                current.level,
                len(frame_pool),
                self._pending_obligation_count(pending_by_level, current),
                self._pending_bucket_sizes(pending_by_level),
                [item.pre_state for item in frame_pool],
            )
            self._update_status_box(
                stage="solve-obligations",
                conjuncts_at_round_start=len(self.strengthening_conjuncts),
                current_round=current.level,
                current_iter=self.proof_obligations_solved,
                remaining_ctis=self._pending_obligation_count(
                    pending_by_level, current
                ),
                cumulative_ctis_eliminated=self.total_num_ctis_eliminated,
                cumulative_total_ctis=self.cumulative_total_ctis,
            )

            clause, covered_ids = self._learn_clause_for_obligations(frame_pool)
            clauses = [clause] if clause is not None else []
            if not clauses:
                expanded_frontier_cti = self._query_expanded_frontier_witness(
                    current.frame_level
                )
                if expanded_frontier_cti is not None:
                    self._record_frontier_witness(current.frame_level, expanded_frontier_cti)
                    expanded_obligation = self._make_obligation(
                        current.frame_level,
                        expanded_frontier_cti,
                        parent_id=self._obligation_id(current),
                    )
                    expanded_predecessor = self.query_predecessor(
                        current.frame_level,
                        expanded_obligation.pre_state,
                    )
                    self._enqueue_pending_obligation(
                        pending_by_level,
                        obligation_ids_by_level,
                        current,
                        front=True,
                    )
                    if expanded_predecessor is None:
                        inserted = self._enqueue_pending_obligation(
                            pending_by_level,
                            obligation_ids_by_level,
                            replace(expanded_obligation, predecessor_checked=True),
                        )
                        if inserted:
                            self.cumulative_total_ctis += 1
                        logging.info(
                            "Expanded frontier pool level=%d next_pre=%s inserted=%s",
                            current.frame_level,
                            expanded_obligation.pre_state,
                            inserted,
                        )
                        continue
                    if current.frame_level == 1:
                        logging.error(
                            "Expanded frontier witness reached F0 predecessor initial_pre=%s initial_post=%s bad_post=%s",
                            expanded_predecessor.getCTIStateString(),
                            expanded_predecessor.getPostStateString(),
                            expanded_obligation.post_state,
                        )
                        return False
                    inserted_expanded = self._enqueue_pending_obligation(
                        pending_by_level,
                        obligation_ids_by_level,
                        expanded_obligation,
                        front=True,
                    )
                    predecessor_obligation = self._make_obligation(
                        current.frame_level - 1,
                        expanded_predecessor,
                        parent_id=self._obligation_id(expanded_obligation),
                        origin=expanded_obligation.origin,
                    )
                    inserted_predecessor = self._enqueue_pending_obligation(
                        pending_by_level,
                        obligation_ids_by_level,
                        predecessor_obligation,
                        front=True,
                    )
                    if inserted_expanded:
                        self.cumulative_total_ctis += 1
                    if inserted_predecessor:
                        self.cumulative_total_ctis += 1
                    logging.info(
                        "Expanded frontier witness queued predecessor source_level=%d predecessor_level=%d expanded_pre=%s predecessor_pre=%s",
                        current.frame_level,
                        predecessor_obligation.frame_level,
                        expanded_obligation.pre_state,
                        predecessor_obligation.pre_state,
                    )
                    continue

                clause, covered_ids = self._learn_clause_for_obligations(
                    frame_pool,
                    llm_rounds=self._aggregate_llm_rounds_after_frontier_exhaustion,
                )
                clauses = [clause] if clause is not None else []
                if not clauses:
                    aggregate_clause = self._aggregate_blocker_for_obligations(frame_pool)
                    if aggregate_clause is None:
                        logging.info(
                            "No admissible clause and no aggregate blocker level=%d unsolved=%d",
                            current.frame_level,
                            len(frame_pool),
                        )
                        return False
                    if not self._is_clause_admissible_to_frame(
                        max(current.frame_level - 1, 0),
                        aggregate_clause,
                    ):
                        logging.info(
                            "Aggregate blocker was not admissible level=%d clause=%s",
                            current.frame_level,
                            aggregate_clause,
                        )
                        return False
                    clause = aggregate_clause
                    covered_ids = {
                        str(hash(self._obligation_to_cti(item))) for item in frame_pool
                    }
                    clauses = [clause]

            logging.info(
                "Selected clause(s) for frame bucket level=%d size=%d clauses=%s",
                current.frame_level,
                len(frame_pool),
                self._format_clause_refs(clauses),
            )
            for clause in clauses:
                logging.info(
                    "Selected clause detail level=%d bucket_size=%d clause_name=%s clause=%s",
                    current.frame_level,
                    len(frame_pool),
                    self._clause_name(clause),
                    clause,
                )
            for clause in clauses:
                inserted = self._insert_clause_up_to_level(
                    current.frame_level,
                    clause,
                    emit_snapshot=False,
                )
                logging.info(
                    "Added clause for frame bucket level=%d size=%d clause_name=%s clause=%s inserted=%s target=%s",
                    current.frame_level,
                    len(frame_pool),
                    self._clause_name(clause),
                    clause,
                    inserted,
                    self._describe_frame_for_clause(current.frame_level, clause),
                )

            removed = 0
            survivors = []
            for item in frame_pool:
                item_id = str(hash(self._obligation_to_cti(item)))
                if item_id in covered_ids:
                    removed += 1
                    continue
                survivors.append(item)
            if removed == 0:
                logging.error(
                    "Admitted clause did not cover any same-frame obligation level=%d clause=%s",
                    current.frame_level,
                    clause,
                )
                return False

            self._replace_pending_level(
                pending_by_level,
                obligation_ids_by_level,
                current.frame_level,
                survivors,
            )
            self.total_num_ctis_eliminated += removed
            self.blocked_obligations += len(clauses)
            self.proof_obligations_solved += removed
            logging.info(
                "Solved obligations from frame bucket level=%d clauses_added=%d obligations_blocked=%d remaining_same_frame=%d total_pending=%d",
                current.frame_level,
                len(clauses),
                removed,
                len(survivors),
                self._pending_obligation_count(pending_by_level),
            )
            self._update_status_box(
                stage="solve-obligations",
                current_round=current.level,
                current_iter=self.proof_obligations_solved,
                remaining_ctis=self._pending_obligation_count(pending_by_level),
                cumulative_ctis_eliminated=self.total_num_ctis_eliminated,
                cumulative_total_ctis=self.cumulative_total_ctis,
            )

    def _solve_obligation(self, obligation: ProofObligation) -> bool:
        return self._solve_obligations([obligation])

    def _block_push_failure_witness(self, level: int, cti: CTI) -> bool:
        obligation = self._make_obligation(level, cti, origin="push_failure")
        clause, covered_ids = self._learn_clause_for_push_failure(obligation)
        if clause is None:
            logging.info(
                "No admissible local blocker for push failure level=%d pre=%s",
                level,
                obligation.pre_state,
            )
            return False

        obligation_id = str(hash(self._obligation_to_cti(obligation)))
        if obligation_id not in covered_ids:
            logging.error(
                "Local push-failure blocker did not cover witness level=%d clause=%s pre=%s",
                level,
                clause,
                obligation.pre_state,
            )
            return False

        inserted = self._insert_clause_up_to_level(
            obligation.frame_level,
            clause,
            emit_snapshot=False,
        )
        logging.info(
            "Local push-failure blocking level=%d clause_name=%s clause=%s inserted=%s target=%s pre=%s",
            obligation.frame_level,
            self._clause_name(clause),
            clause,
            inserted,
            self._describe_frame_for_clause(obligation.frame_level, clause),
            obligation.pre_state,
        )
        if not inserted:
            logging.info(
                "Local push-failure blocker made no frame change level=%d clause_name=%s",
                obligation.frame_level,
                self._clause_name(clause),
            )
            return False
        return True

    def _block_frontier(self, level: int) -> bool:
        while True:
            self._update_status_box(stage="block-frontier", current_round=level)
            frontier_cti = self.query_frontier_bad_successor(level)
            if frontier_cti is None:
                logging.info("Frontier level=%d produced no witness", level)
                return True
            self._record_frontier_witness(level, frontier_cti)
            logging.info(
                "Frontier level=%d produced witness pre=%s post=%s",
                level,
                frontier_cti.getCTIStateString(),
                frontier_cti.getPrimedCTIStateString(),
            )
            self.total_num_cti_elimination_rounds = max(
                self.total_num_cti_elimination_rounds, level
            )
            frontier_obligation = self._make_obligation(level, frontier_cti)
            if not self._solve_obligation(frontier_obligation):
                return False

    def _push_clauses_forward(self) -> Optional[int]:
        push_block_attempts: Dict[
            Tuple[int, str, Tuple[str, ...], Tuple[str, ...]], int
        ] = {}
        self._update_status_box(
            stage="push-clauses",
            current_round=max(len(self.frames) - 1, 0),
        )
        for level in range(1, len(self.frames) - 1):
            target_level = level + 1
            while True:
                if self._frame_clauses(level) == self._frame_clauses(target_level):
                    logging.info(
                        "Detected early IC3 fixpoint before clause pushing level=%d",
                        level,
                    )
                    return level
                restart_level_scan = False
                for clause in list(self._frame_clauses(level)):
                    while clause not in self._frame_clauses(target_level):
                        clause_name = self._clause_name(clause)
                        source_frame_desc = self._describe_frame_for_clause(
                            level, clause
                        )
                        target_frame_desc = self._describe_frame_for_clause(
                            target_level, clause
                        )
                        logging.info(
                            "Attempting clause push clause_name=%s clause=%s source=%s target=%s",
                            clause_name,
                            clause,
                            source_frame_desc,
                            target_frame_desc,
                        )
                        self.relative_checks += 1
                        push_cti = self._cached_clause_counterexample(
                            level,
                            clause,
                            log_context="IC3 push",
                            success_outcome="pushable",
                        )
                        if push_cti is None:
                            self._add_clause_to_frame(target_level, clause)
                            self.push_successes += 1
                            self._update_status_box(
                                stage="push-clauses",
                                current_round=target_level,
                            )
                            logging.info(
                                "Clause push succeeded clause_name=%s clause=%s source=%s target=%s",
                                clause_name,
                                clause,
                                source_frame_desc,
                                self._describe_frame_for_clause(target_level, clause),
                            )
                            if self._frame_clauses(level) == self._frame_clauses(
                                target_level
                            ):
                                logging.info(
                                    "Detected early IC3 fixpoint during clause pushing level=%d",
                                    level,
                                )
                                return level
                            break
                        self.push_failures += 1
                        logging.info(
                            "Clause push failed clause_name=%s clause=%s source=%s target=%s pre=%s post=%s",
                            clause_name,
                            clause,
                            source_frame_desc,
                            target_frame_desc,
                            push_cti.getCTIStateString(),
                            push_cti.getPostStateString(),
                        )
                        self._update_status_box(
                            stage="push-clauses",
                            current_round=level,
                        )
                        attempt_key = (
                            level,
                            clause,
                            self._frame_clauses(level),
                            self._frame_clauses(target_level),
                        )
                        attempts = push_block_attempts.get(attempt_key, 0)
                        if attempts >= self._max_push_block_retries:
                            logging.info(
                                "Deferring clause push clause_name=%s clause=%s source=%s target=%s after %d failed blocking attempts",
                                clause_name,
                                clause,
                                source_frame_desc,
                                target_frame_desc,
                                attempts,
                            )
                            break
                        push_block_attempts[attempt_key] = attempts + 1
                        source_frame_before = self._frame_clauses(level)
                        if not self._block_push_failure_witness(level, push_cti):
                            logging.info(
                                "Leaving clause in source=%s after unresolved push failure clause_name=%s clause=%s",
                                source_frame_desc,
                                clause_name,
                                clause,
                            )
                            break
                        if self._frame_clauses(level) != source_frame_before:
                            logging.info(
                                "Restarting clause push scan level=%d after source frame changed",
                                level,
                            )
                            restart_level_scan = True
                    if restart_level_scan:
                        break
                if not restart_level_scan:
                    break
        return None

    def _finalize_ic3_success(self, level: int) -> bool:
        if self.specname != "MongoLoglessDynamicRaft":
            self._greedy_minimize_final_frame_clauses(level)

        self._update_status_box(
            stage="final-exact-check",
            current_round=level,
        )
        final_clauses = list(self._frame_clauses(level))
        final_base_inv = self._conjunction_expr(
            final_clauses,
            include_typeok=True,
        )
        final_target_inv = self._conjunction_expr(
            final_clauses,
            include_typeok=False,
        )
        if not self._holds_on_initial_states(final_target_inv):
            logging.warning(
                "Final exact inductive check failed on initial states target=%s",
                final_target_inv,
            )
            self.is_inductive = False
            return False

        exact_counterexample = self._find_final_inductive_counterexample(
            final_base_inv,
            final_target_inv,
        )
        if exact_counterexample is not None:
            logging.warning(
                "Final exact inductive check failed pre=%s post=%s",
                exact_counterexample.getCTIStateString(),
                exact_counterexample.getPostStateString(),
            )
            if self._counterexample_starts_from_initial_state(
                exact_counterexample
            ) and not self._state_violates_expr(
                self.safety,
                exact_counterexample.getPostStateString(),
            ):
                violated_clauses = self._clauses_violated_by_state(
                    final_clauses,
                    exact_counterexample.getPostStateString(),
                )
                self._raise_unsound_clause_admission(
                    reason="final exact inductive witness from initial state",
                    frame_level=level,
                    counterexample=exact_counterexample,
                    violated_clauses=violated_clauses,
                )
            logging.error(
                "Fixpoint exact consecution failed; stopping without recovery level=%d",
                level,
            )
            self.is_inductive = False
            return False

        self.is_inductive = True
        self._set_output_frame(level)
        self._update_status_box(stage="done", current_round=level, remaining_ctis=0)
        self._write_ind_inv()
        return True

    def _do_invgen_ic3(self):
        self.save_java_version_info()
        self._init_frames()
        frontier_level = 1
        while True:
            logging.info("IC3 frontier start level=%d", frontier_level)
            self._update_status_box(
                stage="block-frontier",
                current_round=frontier_level,
            )
            if not self._block_frontier(frontier_level):
                self.is_inductive = False
                return False
            new_level = self._append_empty_frame()
            self._update_status_box(stage="push-clauses", current_round=new_level)
            fixpoint_level = self._push_clauses_forward()
            if fixpoint_level is None:
                self._update_status_box(
                    stage="check-fixpoint",
                    current_round=new_level,
                )
                fixpoint_level = self._find_fixpoint_level()
            else:
                self._update_status_box(
                    stage="check-fixpoint",
                    current_round=fixpoint_level,
                )
            if fixpoint_level is not None:
                return self._finalize_ic3_success(fixpoint_level)
            frontier_level += 1

    def do_invgen(self):
        return self._do_invgen_ic3()

    def run(self):
        tstart = time.time()
        self.do_invgen()
        self.total_duration_secs = time.time() - tstart

    def is_inv_inductive(self):
        return self.is_inductive
