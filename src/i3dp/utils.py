import re
from typing import List, Set, Dict, Any, Optional


class CTI:
    """Represents a single counterexample to induction (CTI) state."""

    def __init__(
        self,
        cti_str: Optional[str] = None,
        cti_lines: Optional[List[str]] = None,
        post_cti_str: Optional[str] = None,
        post_cti_lines: Optional[List[str]] = None,
        action_name: Optional[str] = None,
        pre: Optional[Dict[str, Any]] = None,
        post: Optional[Dict[str, Any]] = None,
    ):
        # Backward compatibility for older tests/callers using CTI(pre=..., post=...).
        if pre is not None or post is not None:
            self.pre = pre or {}
            self.post = post or {}
            ordered_keys = sorted(self.pre.keys())
            self.cti_lines = [f"/\\ {k} = {self.pre[k]}" for k in ordered_keys]
            self.cti_str = " ".join(self.cti_lines)
            ordered_post_keys = sorted(self.post.keys())
            self.post_cti_lines = [
                f"/\\ {k} = {self.post[k]}" for k in ordered_post_keys
            ]
            self.post_cti_str = " ".join(self.post_cti_lines)
            self.action_name = action_name
            return

        if cti_str is None:
            raise TypeError("cti_str is required when pre/post are not provided")

        self.pre = None
        self.post = None
        self.cti_str = cti_str
        self.action_name = action_name
        self.cti_lines = cti_lines or []
        self.post_cti_str = post_cti_str or ""
        self.post_cti_lines = post_cti_lines or []

    def getCTIStateString(self) -> str:
        return self.cti_str

    def getPostStateString(self) -> str:
        return self.post_cti_str

    def getPrimedCTIStateString(self) -> str:
        """Return CTI as TLA+ state string where variables are primed."""
        return self._primed_state_string(self.cti_lines)

    def getPostPrimedStateString(self) -> str:
        """Return CTI post-state string where variables are primed."""
        return self._primed_state_string(self.post_cti_lines)

    @staticmethod
    def _primed_state_string(cti_lines: List[str]) -> str:
        assignments = []
        current_assignment: List[str] = []

        primed_state_vars = []
        for cti_line in cti_lines:
            cti_line = cti_line.strip()
            if not cti_line:
                continue
            if cti_line.startswith("/\\"):
                cti_line = cti_line[2:].strip()
            if "=" in cti_line:
                if current_assignment:
                    assignments.append(" ".join(current_assignment))
                current_assignment = [cti_line]
                continue
            if current_assignment:
                current_assignment.append(cti_line)

        if current_assignment:
            assignments.append(" ".join(current_assignment))

        for assignment in assignments:
            first_equals = assignment.index("=")
            varname = assignment[:first_equals].strip()
            varval = assignment[first_equals + 1 :].strip()
            primed_state_vars.append(f"/\\ {varname}' = {varval}")
        primed_state = " ".join(primed_state_vars)
        return primed_state

    def getActionName(self) -> Optional[str]:
        return self.action_name

    def setActionName(self, action_name: Optional[str]) -> None:
        self.action_name = action_name

    def __hash__(self) -> int:
        return hash((self.cti_str, self.post_cti_str))

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, CTI):
            return NotImplemented
        return self.cti_str == other.cti_str and self.post_cti_str == other.post_cti_str

    def __str__(self) -> str:
        if self.post_cti_str:
            return f"PRE: {self.cti_str}\nPOST: {self.post_cti_str}"
        return self.cti_str

    def __lt__(self, other: object) -> bool:
        if not isinstance(other, CTI):
            return NotImplemented
        return (self.cti_str, self.post_cti_str) < (other.cti_str, other.post_cti_str)


def chunks(seq: List[Any], n_chunks: int):
    """Splits a given iterable into n evenly (as possible) sized chunks."""
    N = len(seq)
    if N == 0:
        return iter(())

    k = min(max(n_chunks, 1), N)
    base = N // k
    remainder = N % k

    out = []
    start = 0
    for i in range(k):
        size = base + (1 if i < remainder else 0)
        out.append(seq[start : start + size])
        start += size
    return iter(out)


def greplines(pattern: str, lines: List[str]) -> List[str]:
    return [ln for ln in lines if re.search(pattern, ln)]
