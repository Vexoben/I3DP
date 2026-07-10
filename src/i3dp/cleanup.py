"""Resource cleanup utilities for I3DP.

This module provides functions to clean up temporary files generated during
I3DP runs. Cleanup is automatically triggered before each new run starts.

Cleanup Categories:
    - Generated TLA+ files (*.tla, *.cfg) in gen_tla/
    - TLC state files and checkpoints in states/
    - Temporary files in tmp/
    - Invariant cache files (*.inv, *_invs.cache)
    - Trace exploration files (*_TTrace_*.tla, *_TTrace_*.cfg)
    - IC3/Apalache logs in ic3-out/
    - Results directory (optional, controlled by keep_results)

Usage:
    # Pre-run cleanup (scoped to one spec, safe for concurrent runs)
    cleanup.cleanup(spec_dir, specname="two_phase_commit")

    # Full cleanup (deletes everything, not concurrent-safe)
    cleanup.cleanup(spec_dir)

    # Cleanup including results
    cleanup.cleanup(spec_dir, keep_results=False)

    # Dry run (print what would be deleted)
    cleanup.cleanup(spec_dir, dry_run=True)
"""

import logging
import shutil
from pathlib import Path
from typing import Optional

from .config import get_config

CACHE_FILE_PATTERNS = ["*.inv", "*_invs.cache", "*.cache"]
TRACE_FILE_PATTERNS = ["*_TTrace_*.tla", "*_TTrace_*.cfg"]


def _find_project_root(start: Path) -> Path:
    """Return the nearest project root containing setup.py or pyproject.toml."""
    current = start.resolve()
    for candidate in [current, *current.parents]:
        if (candidate / "setup.py").exists() or (candidate / "pyproject.toml").exists():
            return candidate
    return current


def _delete_path(path: Path, dry_run: bool) -> bool:
    """Delete a file or directory if it exists."""
    if not path.exists():
        return False

    if dry_run:
        logging.info(f"[DRY RUN] Would delete: {path}")
        return True

    try:
        if path.is_dir():
            shutil.rmtree(path)
        else:
            path.unlink()
        logging.info(f"Deleted: {path}")
        return True
    except Exception as e:
        logging.warning(f"Failed to delete {path}: {e}")
        return False


def _cleanup_dir(dir_path: Path, dry_run: bool, prefix: Optional[str] = None) -> int:
    """Remove contents from a directory, optionally filtered by prefix.

    Args:
        dir_path: Directory to clean.
        dry_run: If True, only log what would be deleted.
        prefix: If given, only delete items whose name starts with this prefix.
            If None, delete everything (full cleanup).
    """
    if not dir_path.exists():
        return 0

    if prefix:
        items = list(dir_path.glob(f"{prefix}_*"))
    else:
        items = list(dir_path.glob("*"))

    if dry_run:
        logging.info(f"[DRY RUN] Would delete {len(items)} items from {dir_path}")
        return len(items)

    deleted = 0
    for item in items:
        try:
            if item.is_dir():
                shutil.rmtree(item)
            else:
                item.unlink()
            deleted += 1
        except Exception as e:
            logging.warning(f"Failed to delete {item}: {e}")

    if deleted > 0:
        logging.info(f"Deleted {deleted} items from {dir_path}")

    return deleted


def _cleanup_cache_files(spec_path: Path, dry_run: bool) -> int:
    """Remove invariant cache files from spec directory."""
    files_to_delete = []
    for pattern in CACHE_FILE_PATTERNS:
        files_to_delete.extend(spec_path.glob(pattern))

    if dry_run:
        logging.info(
            f"[DRY RUN] Would delete {len(files_to_delete)} cache files from {spec_path}"
        )
        return len(files_to_delete)

    deleted = 0
    for f in files_to_delete:
        try:
            f.unlink()
            deleted += 1
        except Exception as e:
            logging.warning(f"Failed to delete {f}: {e}")

    if deleted > 0:
        logging.info(f"Deleted {deleted} cache files from {spec_path}")

    return deleted


def _cleanup_trace_files(spec_path: Path, dry_run: bool) -> int:
    """Remove trace exploration files emitted next to the benchmark spec."""
    files_to_delete = []
    for pattern in TRACE_FILE_PATTERNS:
        files_to_delete.extend(spec_path.glob(pattern))

    if dry_run:
        logging.info(
            f"[DRY RUN] Would delete {len(files_to_delete)} trace files from {spec_path}"
        )
        return len(files_to_delete)

    deleted = 0
    for file_path in files_to_delete:
        if _delete_path(file_path, dry_run=False):
            deleted += 1
    return deleted


def _cleanup_ic3_out_dirs(spec_path: Path, dry_run: bool) -> int:
    """Remove IC3/Apalache output directories."""
    ic3_dirs = ["ic3-out", "_apalache-out", "apalache-out"]

    deleted = 0
    for ic3_dir_name in ic3_dirs:
        ic3_dir = spec_path / ic3_dir_name
        if ic3_dir.exists():
            if dry_run:
                logging.info(f"[DRY RUN] Would delete: {ic3_dir}")
                deleted += 1
            else:
                try:
                    shutil.rmtree(ic3_dir)
                    deleted += 1
                    logging.info(f"Deleted: {ic3_dir}")
                except Exception as e:
                    logging.warning(f"Failed to delete {ic3_dir}: {e}")

    return deleted


def _cleanup_results_dirs(
    spec_path: Path,
    dry_run: bool,
    specname: Optional[str],
) -> int:
    """Remove results stored under both local and project-root layouts."""
    conf = get_config(str(spec_path))
    project_root = _find_project_root(spec_path)
    effective_specname = specname or spec_path.name
    targets = []
    for path in [
        conf.results_dir,
        project_root / conf.results_dir_name / effective_specname,
    ]:
        if path not in targets:
            targets.append(path)

    deleted = 0
    for target in targets:
        if _delete_path(target, dry_run):
            deleted += 1
    return deleted


def cleanup(
    spec_dir: str,
    dry_run: bool = False,
    keep_results: bool = True,
    specname: Optional[str] = None,
) -> dict:
    """Clean up temporary directories from a previous Endive run.

    This is called automatically before each new run starts.
    Cleans up:
        - Generated TLA+ files in gen_tla/
        - TLC state files in states/
        - Temporary files in tmp/
        - Cache files (*.inv, *_invs.cache)
        - Trace exploration files (*_TTrace_*.tla, *_TTrace_*.cfg)
        - IC3/Apalache output directories

    When specname is provided, only files belonging to that spec are deleted
    from gen_tla/. The states/ and tmp/ directories are cleaned in both modes
    because they are scoped to the benchmark directory itself.

    When specname is None, all contents are deleted (full cleanup).

    Args:
        spec_dir: Path to the benchmark specification directory.
        dry_run: If True, only print what would be deleted.
        keep_results: If True, keep the results directory.
        specname: If given, scope cleanup to files for this spec only.

    Returns:
        Dictionary with counts of deleted items per category.
    """
    spec_path = Path(spec_dir)
    conf = get_config(spec_dir)

    results = {
        "gen_tla": _cleanup_dir(conf.gen_tla_dir, dry_run, prefix=specname),
        "states": _cleanup_dir(conf.states_dir, dry_run),
        "tmp": _cleanup_dir(conf.tmp_dir, dry_run),
        "cache": _cleanup_cache_files(spec_path, dry_run),
        "trace": _cleanup_trace_files(spec_path, dry_run),
        "ic3_out": _cleanup_ic3_out_dirs(spec_path, dry_run),
    }

    if not keep_results:
        results["results"] = _cleanup_results_dirs(spec_path, dry_run, specname)

    total = sum(results.values())
    logging.info(f"Cleanup completed. Deleted {total} items.")

    return results
