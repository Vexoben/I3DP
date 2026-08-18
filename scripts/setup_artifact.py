#!/usr/bin/env python3
"""Prepare an isolated native environment for the I3DP artifact."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import shlex
import subprocess
import sys
import tempfile
import urllib.request
import venv
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Optional, Tuple

PROJECT_ROOT = Path(__file__).resolve().parents[1]
PIP_VERSION = "26.0.1"


@dataclass(frozen=True)
class Asset:
    name: str
    version: str
    url: str
    sha256: str
    executable_suffix: str


APALACHE = Asset(
    name="apalache",
    version="0.52.1",
    url=(
        "https://github.com/apalache-mc/apalache/releases/download/"
        "v0.52.1/apalache-0.52.1.tgz"
    ),
    sha256="c539711703fd2550d8e065e486f0cbc8286846e14c16e92ef93ba3ece0149ef3",
    executable_suffix="bin/apalache-mc",
)


PLATFORM_ASSETS: Dict[Tuple[str, str], Dict[str, Asset]] = {
    ("Darwin", "arm64"): {
        "java": Asset(
            name="java",
            version="25.0.2+10",
            url=(
                "https://github.com/adoptium/temurin25-binaries/releases/download/"
                "jdk-25.0.2%2B10/"
                "OpenJDK25U-jdk_aarch64_mac_hotspot_25.0.2_10.tar.gz"
            ),
            sha256=(
                "74ff6e892924a49767c35eb61251b196" "9c03213819d51065d9b8f9e0238c4f97"
            ),
            executable_suffix="bin/java",
        ),
        "tlaps": Asset(
            name="tlaps",
            version="1.6.0-pre",
            url=(
                "https://github.com/tlaplus/tlapm/releases/download/1.6.0-pre/"
                "tlapm-1.6.0-pre-arm64-darwin.tar.gz"
            ),
            sha256=(
                "ad1cb0a047ac2b5c33d6811d5d57c5" "bfbad4b317cd90299fee4302514f1bebde"
            ),
            executable_suffix="bin/tlapm",
        ),
    },
    ("Linux", "x86_64"): {
        "java": Asset(
            name="java",
            version="25.0.2+10",
            url=(
                "https://github.com/adoptium/temurin25-binaries/releases/download/"
                "jdk-25.0.2%2B10/"
                "OpenJDK25U-jdk_x64_linux_hotspot_25.0.2_10.tar.gz"
            ),
            sha256=(
                "987387933b64b9833846dee373b64044" "0d3e1fd48a04804ec01a6dbf718e8ab8"
            ),
            executable_suffix="bin/java",
        ),
        "tlaps": Asset(
            name="tlaps",
            version="1.6.0-pre",
            url=(
                "https://github.com/tlaplus/tlapm/releases/download/1.6.0-pre/"
                "tlapm-1.6.0-pre-x86_64-linux-gnu.tar.gz"
            ),
            sha256=(
                "bfa5e5350ac1ec7202feecad0a4a71a" "5bb58c16a49660448b35b6f371ba9e2f5"
            ),
            executable_suffix="bin/tlapm",
        ),
    },
}


def normalized_platform() -> Tuple[str, str]:
    """Return the platform key used by the pinned binary manifest."""
    system = platform.system()
    machine = platform.machine().lower()
    aliases = {"aarch64": "arm64", "amd64": "x86_64"}
    return system, aliases.get(machine, machine)


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def download(asset: Asset, destination: Path) -> None:
    print(f"Downloading {asset.name} {asset.version} ...", flush=True)
    request = urllib.request.Request(asset.url, headers={"User-Agent": "I3DP-artifact"})
    with urllib.request.urlopen(request) as response, destination.open("wb") as output:
        while chunk := response.read(1024 * 1024):
            output.write(chunk)
    actual = sha256_file(destination)
    if actual != asset.sha256:
        raise RuntimeError(
            f"Checksum mismatch for {asset.name}: expected {asset.sha256}, got {actual}"
        )


def find_executable(root: Path, suffix: str) -> Path:
    suffix_parts = Path(suffix).parts
    matches = [
        path
        for path in root.rglob(Path(suffix).name)
        if path.is_file() and path.parts[-len(suffix_parts) :] == suffix_parts
    ]
    if len(matches) != 1:
        raise RuntimeError(f"Expected one {suffix} under {root}, found {len(matches)}")
    return matches[0]


def install_asset(asset: Asset, tools_dir: Path) -> Path:
    target = tools_dir / f"{asset.name}-{asset.version}"
    marker = target / ".i3dp-asset.json"
    if marker.is_file():
        metadata = json.loads(marker.read_text(encoding="utf-8"))
        executable = target / metadata["executable"]
        if metadata.get("sha256") == asset.sha256 and executable.is_file():
            print(f"Reusing {asset.name} {asset.version}: {target}")
            return executable

    if target.exists():
        raise RuntimeError(
            f"Refusing to replace unrecognized directory {target}; move it aside and retry"
        )

    tools_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=f".{asset.name}-", dir=tools_dir) as temp:
        temp_dir = Path(temp)
        archive = temp_dir / "asset.tar.gz"
        extracted = temp_dir / "extracted"
        extracted.mkdir()
        download(asset, archive)
        subprocess.run(["tar", "-xzf", str(archive), "-C", str(extracted)], check=True)
        executable = find_executable(extracted, asset.executable_suffix)
        relative_executable = executable.relative_to(extracted)
        extracted.rename(target)

    marker.write_text(
        json.dumps(
            {
                "name": asset.name,
                "version": asset.version,
                "url": asset.url,
                "sha256": asset.sha256,
                "executable": str(relative_executable),
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    installed_executable = target / relative_executable
    installed_executable.chmod(installed_executable.stat().st_mode | 0o111)
    return installed_executable


def venv_python(venv_dir: Path) -> Path:
    return venv_dir / ("Scripts/python.exe" if os.name == "nt" else "bin/python")


def prepare_python(venv_dir: Path) -> Path:
    python = venv_python(venv_dir)
    if not python.is_file():
        print(f"Creating Python environment: {venv_dir}", flush=True)
        venv.EnvBuilder(with_pip=True).create(venv_dir)
    subprocess.run(
        [str(python), "-m", "pip", "install", f"pip=={PIP_VERSION}"], check=True
    )
    subprocess.run(
        [str(python), "-m", "pip", "install", "-e", f"{PROJECT_ROOT}[dev]"],
        check=True,
    )
    subprocess.run([str(python), "-m", "pip", "check"], check=True)
    return python


def tool_home(executable: Path) -> Path:
    if executable.parent.name != "bin":
        raise RuntimeError(f"Unexpected executable layout: {executable}")
    return executable.parent.parent


def write_environment(
    tools_dir: Path,
    venv_dir: Path,
    java: Path,
    apalache: Path,
    tlaps: Optional[Path],
) -> Path:
    env_file = tools_dir / "env.sh"
    path_entries = [
        str(venv_dir / "bin"),
        str(java.parent),
        str(apalache.parent),
    ]
    if tlaps is not None:
        path_entries.append(str(tlaps.parent))
    path_prefix = ":".join(shlex.quote(entry) for entry in path_entries)
    lines = [
        "# Generated by scripts/setup_artifact.py; source this file before running I3DP.",
        f"export VIRTUAL_ENV={shlex.quote(str(venv_dir))}",
        f"export JAVA_HOME={shlex.quote(str(tool_home(java)))}",
        f"export APALACHE_EXE={shlex.quote(str(apalache))}",
        f'export PATH={path_prefix}:"$PATH"',
    ]
    env_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return env_file


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Install pinned I3DP dependencies without modifying the host system"
    )
    parser.add_argument(
        "--with-proofs",
        action="store_true",
        help="also download TLAPS (an additional 0.9-1.1 GB)",
    )
    parser.add_argument(
        "--tools-dir",
        type=Path,
        default=PROJECT_ROOT / ".artifact-tools",
        help="local directory for Java, Apalache, and TLAPS",
    )
    parser.add_argument(
        "--venv-dir",
        type=Path,
        default=PROJECT_ROOT / ".venv",
        help="Python virtual-environment directory",
    )
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    if sys.version_info < (3, 10):
        raise SystemExit(
            "Python 3.10 or newer is required; rerun this script with a newer Python"
        )
    platform_key = normalized_platform()
    platform_assets = PLATFORM_ASSETS.get(platform_key)
    if platform_assets is None:
        supported = ", ".join(f"{system}/{arch}" for system, arch in PLATFORM_ASSETS)
        raise SystemExit(
            f"Unsupported platform {platform_key[0]}/{platform_key[1]}; supported: {supported}"
        )

    tools_dir = args.tools_dir.expanduser().resolve()
    venv_dir = args.venv_dir.expanduser().resolve()
    java = install_asset(platform_assets["java"], tools_dir)
    apalache = install_asset(APALACHE, tools_dir)
    tlaps = (
        install_asset(platform_assets["tlaps"], tools_dir) if args.with_proofs else None
    )
    python = prepare_python(venv_dir)
    env_file = write_environment(tools_dir, venv_dir, java, apalache, tlaps)

    print("\nArtifact environment is ready.")
    print(f"Python:   {python}")
    print(f"Java:     {java}")
    print(f"Apalache: {apalache}")
    if tlaps is not None:
        print(f"TLAPS:    {tlaps}")
    print(f"Run: source {shlex.quote(str(env_file))}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
