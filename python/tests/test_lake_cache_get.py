"""The public cache download script (`scripts/lake-cache-get.sh`).

Runs the script against fake `lake` and `uname` commands that record their
arguments, so no network or Lean toolchain is needed.
"""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/lake-cache-get.sh"

FAKE_LAKE = """#!/usr/bin/env bash
printf '%s\\n' "$*" >> "$CALLS"
if [ -n "${LAKE_CONFIG:-}" ]; then cp "$LAKE_CONFIG" "$CALLS.configuration"; fi
case "$*" in
  *"--package TauCeti"*) exit "${TAU_CETI_STATUS:-0}" ;;
  *"--service lean-pool"*) exit "${POOL_STATUS:-0}" ;;
esac
"""


def run_script(
    tmp_path: Path,
    *arguments: str,
    platform: str = "Linux x86_64",
    **environment: str,
) -> tuple[subprocess.CompletedProcess[str], list[str]]:
    """Run the script in a scratch repository with fake tools on PATH."""
    repository = tmp_path / "repository"
    (repository / "scripts").mkdir(parents=True)
    shutil.copy(SCRIPT, repository / "scripts/lake-cache-get.sh")
    subprocess.run(["git", "init", "-q", str(repository)], check=True)
    tools = tmp_path / "bin"
    tools.mkdir()
    (tools / "lake").write_text(FAKE_LAKE)
    system, machine = platform.split()
    (tools / "uname").write_text(
        f'#!/usr/bin/env bash\n[ "$1" = -s ] && echo {system} || echo {machine}\n'
    )
    for tool in tools.iterdir():
        tool.chmod(0o755)
    calls = tmp_path / "calls"
    process_environment = {
        **os.environ,
        "PATH": f"{tools}{os.pathsep}{os.environ['PATH']}",
        "CALLS": str(calls),
        **environment,
    }
    result = subprocess.run(
        ["bash", "lake-cache-get.sh", *arguments],
        cwd=repository / "scripts",
        env=process_environment,
        capture_output=True,
        text=True,
    )
    return result, calls.read_text().splitlines() if calls.exists() else []


def test_downloads_mathlib_tau_ceti_and_the_pool(tmp_path: Path) -> None:
    """Each cache is fetched in order, the pool from the configured URL."""
    result, calls = run_script(
        tmp_path, "--max-revs=7", LEAN_POOL_CACHE_URL="https://cache.example/"
    )
    assert result.returncode == 0, result.stderr
    assert calls == [
        "exe cache get",
        "cache get --package TauCeti --service tauceti --repo TauCetiProject/TauCeti",
        "cache get --service lean-pool --repo LeanPool/lean-pool --max-revs=7",
    ]
    configuration = (tmp_path / "calls.configuration").read_text()
    assert 'artifactEndpoint = "https://cache.example/artifacts"' in configuration
    assert 'revisionEndpoint = "https://cache.example/revisions"' in configuration
    assert "https://cache.taucetiproject.org/artifacts" in configuration


def test_a_tau_ceti_miss_is_not_fatal(tmp_path: Path) -> None:
    """Without Tau Ceti outputs, `lake build` compiles those modules instead."""
    result, calls = run_script(
        tmp_path, LEAN_POOL_CACHE_URL="https://cache.example", TAU_CETI_STATUS="1"
    )
    assert result.returncode == 0
    assert "lake build compiles those modules" in result.stderr
    assert calls[-1].startswith("cache get --service lean-pool")


def test_a_pool_miss_fails(tmp_path: Path) -> None:
    """A failed pool download is reported, with what to try next."""
    result, _ = run_script(
        tmp_path, LEAN_POOL_CACHE_URL="https://cache.example", POOL_STATUS="1"
    )
    assert result.returncode == 1
    assert "--max-revs" in result.stderr


@pytest.mark.parametrize(
    ("platform", "environment", "message"),
    [
        ("Darwin arm64", {"LEAN_POOL_CACHE_URL": "https://x"}, "Linux x86_64"),
        ("Linux aarch64", {"LEAN_POOL_CACHE_URL": "https://x"}, "Linux x86_64"),
        ("Linux x86_64", {"LEAN_POOL_CACHE_URL": ""}, "not online yet"),
    ],
)
def test_refuses_without_a_matching_cache(
    tmp_path: Path, platform: str, environment: dict[str, str], message: str
) -> None:
    """Other platforms and an unset cache URL stop before downloading."""
    result, calls = run_script(tmp_path, platform=platform, **environment)
    assert result.returncode == 1
    assert message in result.stderr
    assert calls == []


def test_rejects_bad_arguments(tmp_path: Path) -> None:
    """Unknown options and non-numeric revision limits are usage errors."""
    for argument in ("--fast", "--max-revs=many"):
        result, calls = run_script(tmp_path / argument, argument)
        assert result.returncode == 2
        assert calls == []
