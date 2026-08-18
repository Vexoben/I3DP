"""Centralized configuration for i3dp package."""

import os
import platform
import shutil
import subprocess
from pathlib import Path
from typing import Optional


PROJECT_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_TLA2TOOLS_JAR = PROJECT_ROOT / "lib" / "tla2tools-checkall.jar"


def _get_env_or_default(env_var: str, default: str) -> str:
    """Get value from environment variable or return default."""
    return os.environ.get(env_var, default)


def _get_env_bool_or_default(env_var: str, default: bool) -> bool:
    """Get a boolean value from environment variable or return default."""
    value = os.environ.get(env_var)
    if value is None:
        return default
    return value.strip().lower() in {"1", "true", "yes", "on"}


def _find_java() -> str:
    """Find a working Java binary.

    Resolution order:
    1. JAVA_EXE environment variable
    2. JAVA_HOME/bin/java
    3. 'java' on PATH (verified to actually work)
    4. macOS: /usr/libexec/java_home to locate installed JDKs
    """
    # 1. Explicit env var
    env_exe = os.environ.get("JAVA_EXE")
    if env_exe:
        return env_exe

    # 2. JAVA_HOME
    java_home = os.environ.get("JAVA_HOME")
    if java_home:
        candidate = Path(java_home) / "bin" / "java"
        if candidate.is_file():
            return str(candidate)

    # 3. 'java' on PATH — verify it actually runs
    java_path = shutil.which("java")
    if java_path:
        try:
            result = subprocess.run(
                [java_path, "-version"],
                capture_output=True,
                timeout=5,
            )
            if result.returncode == 0:
                return java_path
        except (subprocess.SubprocessError, OSError):
            pass

    # 4. macOS: ask java_home helper, then scan standard JDK locations
    if platform.system() == "Darwin":
        try:
            result = subprocess.run(
                ["/usr/libexec/java_home"],
                capture_output=True,
                text=True,
                timeout=5,
            )
            if result.returncode == 0:
                candidate = Path(result.stdout.strip()) / "bin" / "java"
                if candidate.is_file():
                    return str(candidate)
        except (subprocess.SubprocessError, OSError):
            pass

        # Direct scan of standard macOS JDK install location
        jvm_dir = Path("/Library/Java/JavaVirtualMachines")
        if jvm_dir.is_dir():
            for jdk in sorted(jvm_dir.iterdir(), reverse=True):
                candidate = jdk / "Contents" / "Home" / "bin" / "java"
                if candidate.is_file():
                    return str(candidate)

    # Fall back to bare 'java' and let it fail later with a clear TLCError
    return "java"


def _resolve_path(path_str: str, base_dir: Optional[Path] = None) -> Path:
    """Resolve a path string to a Path object.

    If base_dir is provided, resolves relative to that directory.
    Otherwise, resolves relative to current working directory.
    """
    path = Path(path_str)
    if base_dir is not None and not path.is_absolute():
        return (base_dir / path).resolve()
    return path.resolve()


class Config:
    """Centralized configuration for paths and constants."""

    def __init__(self, base_dir=None):
        """Initialize configuration.

        Args:
            base_dir: Base directory for relative paths. If None, uses CWD.
                    If None, attempts to find project root automatically.
        """
        if base_dir is None:
            test_dir = Path.cwd()
            while not (
                (test_dir / "setup.py").exists()
                or (test_dir / "pyproject.toml").exists()
            ):
                parent = test_dir.parent
                if parent == test_dir:
                    break
                test_dir = parent
            base_dir = test_dir
        self._base_dir = Path(base_dir).resolve()

        # External tools - allow runtime environment variable changes
        self._update_paths()

        # Keep startup free of TLC subprocess probes. The bundled TLC jar
        # supports both -checkAllInvariants and -noGenerateSpecTE, while
        # non-standard jars can still override either capability explicitly.
        self.tlc_supports_check_all_invariants = _get_env_bool_or_default(
            "I3DP_TLC_SUPPORTS_CHECK_ALL_INVARIANTS", True
        )
        self.tlc_supports_no_generate_spec_te = _get_env_bool_or_default(
            "I3DP_TLC_SUPPORTS_NO_GENERATE_SPEC_TE", True
        )

    def _update_paths(self) -> None:
        """Update paths from current environment variables."""
        # External tools - allow runtime environment variable changes
        self.java_exe = _find_java()
        jar_env = os.environ.get("TLA2TOOLS_JAR")
        self.tla2tools_jar_path = (
            _resolve_path(jar_env, self._base_dir)
            if jar_env
            else DEFAULT_TLA2TOOLS_JAR
        )

        # Directory names
        self.gen_tla_dir_name = _get_env_or_default("GEN_TLA_DIR", "gen_tla")
        self.states_dir_name = _get_env_or_default("STATES_DIR", "states")
        self.results_dir_name = _get_env_or_default("RESULTS_DIR", "results")
        self.tmp_dir_name = _get_env_or_default("TMP_DIR", "tmp")

        # Directory paths (relative to base_dir)
        self.gen_tla_dir = self._base_dir / self.gen_tla_dir_name
        self.states_dir = self._base_dir / self.states_dir_name
        self.results_dir = self._base_dir / self.results_dir_name
        self.tmp_dir = self._base_dir / self.tmp_dir_name

    def ensure_directories(self) -> None:
        """Create all configured directories if they don't exist."""
        for dir_path in [
            self.gen_tla_dir,
            self.states_dir,
            self.results_dir,
            self.tmp_dir,
        ]:
            dir_path.mkdir(parents=True, exist_ok=True)

    def get_gen_tla_dir(self, spec_name: Optional[str] = None) -> Path:
        """Get the gen_tla directory, optionally spec-specific."""
        if spec_name:
            return self.gen_tla_dir / spec_name
        return self.gen_tla_dir

    def get_states_dir(self, name: Optional[str] = None) -> Path:
        """Get the states directory, optionally with a subdirectory."""
        if name:
            return self.states_dir / name
        return self.states_dir

    def get_results_dir(self, spec_name: Optional[str] = None) -> Path:
        """Get the results directory, optionally spec-specific."""
        if spec_name:
            return self.results_dir / spec_name
        return self.results_dir

    def get_tmp_dir(self, name: Optional[str] = None) -> Path:
        """Get the tmp directory, optionally with a subdirectory."""
        if name:
            return self.tmp_dir / name
        return self.tmp_dir


# Global default configuration instance
_default_config: Optional[Config] = None


def get_config(base_dir: Optional[str] = None, refresh: bool = False) -> Config:
    """Get the global configuration instance.

    Args:
        base_dir: Base directory for paths. If None, uses cached or CWD.
        refresh: If True, recreates the config instance.

    Returns:
        The global Config instance.
    """
    global _default_config
    if _default_config is None or refresh:
        _default_config = Config(base_dir)
    elif base_dir and str(base_dir) != str(_default_config._base_dir):
        _default_config = Config(base_dir)
    return _default_config


def set_base_dir(base_dir: str) -> None:
    """Set a new base directory and refresh configuration."""
    get_config(base_dir=base_dir, refresh=True)
