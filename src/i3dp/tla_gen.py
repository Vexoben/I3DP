import logging
import os
import re
from collections.abc import Sequence

from .llm_interface import (
    ClaudeCodeError,
    LLMExecutionLogError,
    generate_separator_with_llm,
    build_quantifier_templates,
    extract_quantifiers_from_text,
)

# Constants for quantifier pattern matching
QUANT_PATTERN = r"^(\\[AE]\s+\w+\s+\\in\s+[^:]+:\s*)+"
QUANT_PATTERN_SINGLE = r"^(\\[AE])\s+(\w+)\s+\\in\s+([^:]+):\s*"


def _remove_redundant_quantifiers(clause: str) -> str:
    """Remove redundant duplicate quantifiers from clause prefix."""
    match = re.match(QUANT_PATTERN, clause)
    if not match:
        return clause

    quant_prefix = match.group(0)
    body = clause[len(quant_prefix) :]

    seen = set()
    unique_quants = []

    remaining = quant_prefix

    while remaining.strip():
        single_match = re.match(QUANT_PATTERN_SINGLE, remaining)
        if not single_match:
            break

        quant = single_match.group(0).strip()
        var_name = single_match.group(2)

        if var_name not in seen:
            seen.add(var_name)
            unique_quants.append(quant)

        remaining = remaining[len(single_match.group(0)) :]

    total_original = len(re.findall(r"\\[AE]\s+\w+\s+\\in", quant_prefix))

    if len(unique_quants) < total_original:
        return " ".join(unique_quants) + " " + body

    return clause


def generate_invs_with_llm(
    spec_name: str,
    spec_dir: str,
    model_name: str,
    ctis,
    existing_clauses: Sequence[str] = (),
    known_true_clauses: Sequence[str] = (),
    known_false_clauses: Sequence[str] = (),
    known_false_counterexamples: dict[str, str] | None = None,
    max_invs: int = 0,
    log_quant_templates: bool = True,
) -> dict:
    """Generate complete invariant clauses using LLM (quantifiers included)."""
    invs = set()
    invs_symb_strs = []

    if isinstance(ctis, Sequence) and not isinstance(ctis, (str, bytes)):
        cti_list = list(ctis)
    else:
        cti_list = sorted(ctis)
    combined_bad_states = "\n---\n".join(str(cti) for cti in cti_list)

    spec_path = os.path.join(spec_dir, f"{spec_name}.tla")
    try:
        with open(spec_path, "r") as f:
            spec_content = f.read()
    except Exception as e:
        logging.warning(f"Could not read spec file {spec_path}: {e}")
        spec_content = ""

    quantifier_templates = build_quantifier_templates(spec_content)
    if log_quant_templates:
        logging.info(
            f"Extracted {len(quantifier_templates)} unique quantifier templates from spec"
        )

    try:
        llm_clauses = generate_separator_with_llm(
            spec_name=spec_name,
            base_dir=spec_dir if spec_dir else ".",
            model_name=model_name,
            bad_state_print=combined_bad_states,
            existing_clauses=list(existing_clauses),
            known_true_clauses=list(known_true_clauses),
            known_false_clauses=list(known_false_clauses),
            known_false_counterexamples=dict(known_false_counterexamples or {}),
        )
        logging.info(f"LLM generated {len(llm_clauses)} complete invariant clauses")

    except (ClaudeCodeError, LLMExecutionLogError):
        raise
    except Exception as e:
        logging.warning(f"Failed to generate clauses with LLM: {e}")
        return {"raw_invs": set(), "pred_invs": []}

    # LLM returns complete clauses with quantifiers already applied
    # Remove any redundant quantifiers that LLM might have generated
    for item in llm_clauses:
        clause = item.get("clause", "").strip()

        # Clean clause: remove redundant quantifiers
        clause_cleaned = _remove_redundant_quantifiers(clause)

        if clause_cleaned and clause_cleaned not in invs:
            invs.add(clause_cleaned)
            invs_symb_strs.append(clause_cleaned)

            if max_invs > 0 and len(invs) >= max_invs:
                break

    logging.info(f"Generated {len(invs)} candidate invariant clauses from LLM")

    return {"raw_invs": invs, "pred_invs": invs_symb_strs}
