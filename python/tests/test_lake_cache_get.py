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
import yaml

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/lake-cache-get.sh"
WORKFLOW = ROOT / ".github/workflows/lake-cache.yml"

FAKE_LAKE = """#!/usr/bin/env bash
printf '%s\\n' "$*" >> "$CALLS"
pwd > "$CALLS.directory"
if [ -n "${LAKE_CONFIG:-}" ]; then cp "$LAKE_CONFIG" "$CALLS.configuration"; fi
case "$*" in
  *"--package TauCeti"*) exit "${TAU_CETI_STATUS:-0}" ;;
  *"--service lean-pool"*) exit "${POOL_STATUS:-0}" ;;
  build*) exit "${BUILD_STATUS:-0}" ;;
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
    (repository / "scripts").mkdir(parents=True, exist_ok=True)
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
        "cache get --package lean-pool --service lean-pool"
        " --repo LeanPool/lean-pool --max-revs=7",
    ]
    configuration = (tmp_path / "calls.configuration").read_text()
    assert 'artifactEndpoint = "https://cache.example/artifacts"' in configuration
    assert 'revisionEndpoint = "https://cache.example/revisions"' in configuration
    assert "https://cache.taucetiproject.org/artifacts" in configuration


def test_uses_the_published_cache_by_default(tmp_path: Path) -> None:
    """The default location is the container that the workflow publishes to."""
    result, _ = run_script(tmp_path, LEAN_POOL_CACHE_URL="")
    assert result.returncode == 0, result.stderr
    configuration = (tmp_path / "calls.configuration").read_text()
    assert (
        'artifactEndpoint = "https://leanpoolcache.blob.core.windows.net/lake/artifacts"'
        in configuration
    )


def test_targets_are_built_from_only_what_they_need(tmp_path: Path) -> None:
    """With targets, outputs are left for `lake build` to download on demand."""
    result, calls = run_script(tmp_path, "LeanPool.Feige.Imports", "LeanPool.Turan")
    assert result.returncode == 0, result.stderr
    assert calls == [
        "exe cache get",
        "cache get --mappings-only --package TauCeti --service tauceti"
        " --repo TauCetiProject/TauCeti",
        "cache get --mappings-only --package lean-pool --service lean-pool"
        " --repo LeanPool/lean-pool --max-revs=100",
        "build LeanPool.Feige.Imports LeanPool.Turan",
    ]
    # `lake build` needs the services to download from.
    assert "lean-pool" in (tmp_path / "calls.configuration").read_text()


def test_a_failed_build_fails(tmp_path: Path) -> None:
    """The build's exit status is the script's."""
    result, _ = run_script(tmp_path, "LeanPool.Feige.Imports", BUILD_STATUS="3")
    assert result.returncode == 3


def test_runs_in_the_project_it_is_called_from(tmp_path: Path) -> None:
    """A project that depends on the pool need not be the root of its repository."""
    project = tmp_path / "repository/scripts"
    project.mkdir(parents=True)
    (project / "lakefile.toml").touch()
    result, _ = run_script(tmp_path)
    assert result.returncode == 0, result.stderr
    assert (tmp_path / "calls.directory").read_text().strip().endswith("/scripts")


def test_a_tau_ceti_miss_is_not_fatal(tmp_path: Path) -> None:
    """Without Tau Ceti outputs, `lake build` compiles those modules instead."""
    result, calls = run_script(
        tmp_path, LEAN_POOL_CACHE_URL="https://cache.example", TAU_CETI_STATUS="1"
    )
    assert result.returncode == 0
    assert "lake build compiles those modules" in result.stderr
    assert "--service lean-pool" in calls[-1]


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
    ],
)
def test_refuses_without_a_matching_cache(
    tmp_path: Path, platform: str, environment: dict[str, str], message: str
) -> None:
    """Other platforms stop before downloading."""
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


def plan_publication(
    tmp_path: Path, public_check: str, **configuration: str
) -> tuple[int, list[str], str]:
    """Execute the workflow's plan step with a stub publication and planner."""
    step = next(
        step
        for step in yaml.safe_load(WORKFLOW.read_text())["jobs"]["plan"]["steps"]
        if step.get("id") == "plan"
    )
    output = tmp_path / "output"
    calls = tmp_path / "calls"
    identifier = "11111111-2222-3333-4444-555555555555"
    environment = os.environ | {
        "ENABLED": "true",
        "PUBLIC_URL": "https://account.blob.core.windows.net/cache",
        "AZURE_CLIENT_ID": identifier,
        "AZURE_TENANT_ID": identifier,
        "CLEAN": "false",
        "REPOSITORY_SCOPE": "LeanPool/lean-pool",
        "PLATFORM": "x86_64-unknown-linux-gnu",
        "GITHUB_OUTPUT": str(output),
        "CALLS": str(calls),
        "PUBLIC_CHECK": public_check,
    }
    wrapper = """
git() { printf '%040d\\n' 0; }
cat() { echo leanprover/lean4:v4.36.0; }
python3() {
  case "$1" in
    */publish-lake-cache.py) echo "verify $2" >> "$CALLS"; return "$PUBLIC_CHECK" ;;
    */plan-build-shards.py) echo plan >> "$CALLS"; echo '{"matrix":{}}' ;;
    *) command python3 "$@" ;;
  esac
}
"""
    status = subprocess.run(
        ["bash", "-c", wrapper + step["run"]],
        env=environment | configuration,
        capture_output=True,
        text=True,
    ).returncode
    invoked = calls.read_text().splitlines() if calls.exists() else []
    return status, invoked, output.read_text() if output.exists() else ""


@pytest.mark.parametrize(
    "missing", ["PUBLIC_URL", "AZURE_CLIENT_ID", "AZURE_TENANT_ID"]
)
def test_partial_configuration_stops_planning(tmp_path: Path, missing: str) -> None:
    """An enabled publisher with incomplete configuration fails before planning."""
    status, calls, output = plan_publication(tmp_path, "1", **{missing: ""})
    assert status == 1
    assert calls == []
    assert output == ""


@pytest.mark.parametrize(
    ("configuration", "public_check", "expected_status", "expected_calls", "publishes"),
    [
        ({"ENABLED": "yes"}, "1", 1, [], False),
        ({}, "0", 0, ["verify verify-public"], False),
        ({}, "1", 0, ["verify verify-public", "plan"], True),
        ({}, "2", 2, ["verify verify-public"], False),
        ({"CLEAN": "true"}, "2", 0, ["plan"], True),
    ],
)
def test_publication_plan_checks_readability_before_building(
    tmp_path: Path,
    configuration: dict[str, str],
    public_check: str,
    expected_status: int,
    expected_calls: list[str],
    publishes: bool,
) -> None:
    """Repair an incomplete map and distinguish a public service outage."""
    status, calls, output = plan_publication(tmp_path, public_check, **configuration)
    assert status == expected_status
    assert calls == expected_calls
    assert ("publish=true\n" in output) == publishes


def test_an_unconfigured_run_is_skipped_rather_than_successful() -> None:
    """Every scheduled run was green for weeks while nothing was published."""
    jobs = yaml.safe_load(WORKFLOW.read_text())["jobs"]
    condition = jobs["plan"]["if"]
    assert "vars.LAKE_CACHE_ENABLED != ''" in condition
    assert "vars.LAKE_CACHE_ENABLED != 'false'" in condition
    # On main every other job waits for the plan, directly or through others.
    waits_for = {name: str(job.get("needs", "")) for name, job in jobs.items()}
    assert all(needs for name, needs in waits_for.items() if name != "plan")
