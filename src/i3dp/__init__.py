"""
I3DP - Automatic Inductive Invariant Inference for TLA+

This package provides tools for automatically inferring inductive invariants
of protocols specified in TLA+ using the TLC model checker.
"""

__version__ = "1.0.0"

from importlib import import_module

__all__ = [
    # Core
    "InductiveInvGen",
    # Data structures
    "CTI",
    # Configuration
    "Config",
    "get_config",
    "set_base_dir",
    # Resource management
    "cleanup",
    # TLA+ generation
    "generate_invs_with_llm",
    # TLC wrapper
    "runtlc",
    "runtlc_check_violated_invariants",
    "TLC_MAX_SET_SIZE",
    "TLCError",
    # LLM interface
    "generate_separator_with_llm",
    "generate_predicates_with_llm",
    "build_quantifier_templates",
    "extract_quantifiers_from_text",
    "parse_invariants_from_llm",
    # Utilities
    "chunks",
    "greplines",
]


_LAZY_EXPORTS = {
    "InductiveInvGen": (".core", "InductiveInvGen"),
    "CTI": (".utils", "CTI"),
    "Config": (".config", "Config"),
    "get_config": (".config", "get_config"),
    "set_base_dir": (".config", "set_base_dir"),
    "cleanup": (".cleanup", None),
    "generate_invs_with_llm": (".tla_gen", "generate_invs_with_llm"),
    "runtlc": (".tlc_wrapper", "runtlc"),
    "runtlc_check_violated_invariants": (
        ".tlc_wrapper",
        "runtlc_check_violated_invariants",
    ),
    "TLC_MAX_SET_SIZE": (".tlc_wrapper", "TLC_MAX_SET_SIZE"),
    "TLCError": (".tlc_wrapper", "TLCError"),
    "generate_separator_with_llm": (".llm_interface", "generate_separator_with_llm"),
    "generate_predicates_with_llm": (
        ".llm_interface",
        "generate_predicates_with_llm",
    ),
    "build_quantifier_templates": (".llm_interface", "build_quantifier_templates"),
    "extract_quantifiers_from_text": (
        ".llm_interface",
        "extract_quantifiers_from_text",
    ),
    "parse_invariants_from_llm": (".llm_interface", "parse_invariants_from_llm"),
    "chunks": (".utils", "chunks"),
    "greplines": (".utils", "greplines"),
}


def __getattr__(name: str):
    target = _LAZY_EXPORTS.get(name)
    if target is None:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")

    module_name, attr_name = target
    module = import_module(module_name, __name__)
    value = module if attr_name is None else getattr(module, attr_name)
    globals()[name] = value
    return value


def __dir__():
    return sorted(set(globals().keys()) | set(__all__))
