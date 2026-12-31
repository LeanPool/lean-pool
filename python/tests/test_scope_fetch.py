"""Check how the scope jobs learn which files a change touches."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest
import yaml

WORKFLOWS = Path(__file__).resolve().parents[2] / ".github/workflows"
SCOPED = ("docs.yml", "python_ci.yml", "workflow_lint.yml")
QUEUE_EVENTS = (
    "github.event_name == 'merge_group' || github.event_name == 'pull_request'"
)


def _jobs(name: str) -> dict:
    return yaml.safe_load((WORKFLOWS / name).read_text())["jobs"]


def _steps(name: str) -> tuple[dict, dict]:
    fetch, classify = _jobs(name)["scope"]["steps"]
    return fetch, classify


def _git(directory: Path, *arguments: str) -> str:
    environment = os.environ | {
        "GIT_AUTHOR_NAME": "t",
        "GIT_AUTHOR_EMAIL": "t@example.org",
        "GIT_COMMITTER_NAME": "t",
        "GIT_COMMITTER_EMAIL": "t@example.org",
    }
    return subprocess.run(
        ["git", "-C", str(directory), *arguments],
        check=True,
        capture_output=True,
        text=True,
        env=environment,
    ).stdout.strip()


def _commit(directory: Path, path: str, text: str) -> str:
    target = directory / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text)
    _git(directory, "add", "-A")
    _git(directory, "commit", "--quiet", "-m", path)
    return _git(directory, "rev-parse", "HEAD")


@pytest.fixture
def origin(tmp_path: Path) -> dict[str, str]:
    """Build a repository with a queued change and a pull request merge commit.

    ``main`` moves from ``start`` to ``base``; the pull request branches from
    ``start`` and its merge commit joins it to ``base``.
    """
    directory = tmp_path / "server" / "pool"
    directory.mkdir(parents=True)
    _git(directory, "init", "--quiet", "--initial-branch=main", ".")
    _git(directory, "config", "uploadpack.allowFilter", "true")
    _git(directory, "config", "uploadpack.allowAnySHA1InWant", "true")
    commits = {"start": _commit(directory, "README.md", "pool\n")}
    commits["base"] = _commit(directory, "LeanPool/Main.lean", "-- main moved\n")
    commits["queued"] = _commit(directory, "python/tool.py", "print(1)\n")
    _git(directory, "checkout", "--quiet", "-b", "change", commits["start"])
    _commit(directory, ".github/workflows/new.yml", "name: new\n")
    _git(directory, "checkout", "--quiet", "--detach", commits["base"])
    _git(directory, "merge", "--quiet", "--no-ff", "-m", "merge", "change")
    commits["merge"] = _git(directory, "rev-parse", "HEAD")
    commits["server"] = (tmp_path / "server").as_uri()
    return commits


def _run_job(
    name: str,
    workspace: Path,
    origin: dict[str, str],
    event: str,
    head: str,
    *,
    script: str | None = None,
    path: str | None = None,
) -> tuple[subprocess.CompletedProcess, str]:
    """Run a scope job's two steps as the runner would, in an empty workspace."""
    fetch, classify = _steps(name)
    workspace.mkdir(exist_ok=True)
    output = workspace.parent / f"{workspace.name}.output"
    output.write_text("")
    environment = os.environ | {
        "GITHUB_SERVER_URL": origin["server"],
        "GITHUB_REPOSITORY": "pool",
        "GITHUB_SHA": origin[head],
        "GITHUB_OUTPUT": str(output),
        "BASE": origin["base"],
        "EVENT": event,
    }
    if path is not None:
        environment["PATH"] = path
    result = subprocess.run(
        ["bash", "-e", "-c", script or fetch["run"]],
        cwd=workspace,
        env=environment,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode == 0:
        subprocess.run(
            ["bash", "-e", "-c", classify["run"]],
            cwd=workspace,
            env=environment,
            check=True,
        )
    return result, output.read_text()


def test_scope_jobs_share_one_bounded_fetch() -> None:
    """Each scope job fetches the same way, without a checkout, under a limit."""
    reference, _ = _steps(SCOPED[0])
    for name in SCOPED:
        job = _jobs(name)["scope"]
        fetch, classify = _steps(name)
        assert fetch == reference, name
        assert fetch["if"] == QUEUE_EVENTS
        assert "uses" not in fetch
        assert "uses" not in classify
        assert "--filter=blob:none" in fetch["run"]
        assert "timeout 120 git fetch" in fetch["run"]
        assert job["timeout-minutes"] == 10
        # Rename detection reads file contents, which this fetch leaves out.
        assert classify["run"].count("git diff --name-only --no-renames") == 2


def test_other_jobs_still_run_when_the_scope_is_unknown() -> None:
    """A scope job that could not fetch must not skip the checks it guards."""
    for name in SCOPED:
        for job_name, job in _jobs(name).items():
            if job_name != "scope":
                assert "needs.scope.result != 'success'" in job["if"], (name, job_name)


@pytest.mark.parametrize(
    ("name", "event", "head", "applicable"),
    [
        ("python_ci.yml", "merge_group", "queued", "true"),
        ("workflow_lint.yml", "merge_group", "queued", "false"),
        ("docs.yml", "merge_group", "queued", "false"),
        ("workflow_lint.yml", "pull_request", "merge", "true"),
        ("python_ci.yml", "pull_request", "merge", "true"),
        ("docs.yml", "pull_request", "merge", "false"),
    ],
)
def test_scope_is_read_from_commits_and_directory_listings(
    tmp_path: Path,
    origin: dict[str, str],
    name: str,
    event: str,
    head: str,
    applicable: str,
) -> None:
    """The classification is unchanged, and no file content is fetched."""
    workspace = tmp_path / "workspace"
    result, output = _run_job(name, workspace, origin, event, head)
    assert result.returncode == 0, result.stderr
    assert output == f"applicable={applicable}\n"
    assert _git(workspace, "rev-parse", "HEAD") == origin[head]
    missing = _git(workspace, "rev-list", "--objects", "--missing=print", "HEAD")
    assert any(line.startswith("?") for line in missing.splitlines())
    assert not (workspace / "README.md").exists()


def test_pull_request_scope_excludes_what_main_gained(
    tmp_path: Path, origin: dict[str, str]
) -> None:
    """A pull request is compared from where it meets its base branch."""
    workspace = tmp_path / "workspace"
    result, _ = _run_job("docs.yml", workspace, origin, "pull_request", "merge")
    assert result.returncode == 0, result.stderr
    names = _git(
        workspace, "diff", "--name-only", "--no-renames", f"{origin['base']}...HEAD"
    )
    assert names.splitlines() == [".github/workflows/new.yml"]


def test_python_scope_sees_a_name_git_quotes(tmp_path: Path) -> None:
    """Git writes a non-ASCII name in quotes; it is still a Python file."""
    directory = tmp_path / "server" / "pool"
    directory.mkdir(parents=True)
    _git(directory, "init", "--quiet", "--initial-branch=main", ".")
    _git(directory, "config", "uploadpack.allowFilter", "true")
    _git(directory, "config", "uploadpack.allowAnySHA1InWant", "true")
    commits = {"base": _commit(directory, "README.md", "pool\n")}
    commits["queued"] = _commit(directory, "python/t\u00e9st.py", "print(1)\n")
    commits["server"] = (tmp_path / "server").as_uri()
    workspace = tmp_path / "workspace"
    result, output = _run_job(
        "python_ci.yml", workspace, commits, "merge_group", "queued"
    )
    assert result.returncode == 0, result.stderr
    names = _git(workspace, "diff", "--name-only", f"{commits['base']}..HEAD")
    assert names.startswith('"python/')
    assert output == "applicable=true\n"


def _stalling_git(tmp_path: Path, stalls: int) -> str:
    """Put a ``git`` first on the path whose first fetches never finish."""
    directory = tmp_path / "bin"
    directory.mkdir()
    real = subprocess.run(
        ["bash", "-c", "command -v git"], capture_output=True, text=True, check=True
    ).stdout.strip()
    counter = tmp_path / "fetches"
    wrapper = directory / "git"
    wrapper.write_text(
        "#!/bin/bash\n"
        'if [ "$1" = fetch ]; then\n'
        f'  echo x >> "{counter}"\n'
        f'  if [ "$(wc -l < "{counter}")" -le {stalls} ]; then sleep 600; fi\n'
        "fi\n"
        f'exec "{real}" "$@"\n'
    )
    wrapper.chmod(0o755)
    return f"{directory}{os.pathsep}{os.environ['PATH']}"


def _quick(script: str) -> str:
    """The same script with a two-second limit and no pause between attempts."""
    assert "timeout 120 git fetch" in script
    assert "sleep 10" in script
    return script.replace("timeout 120 git fetch", "timeout 2 git fetch").replace(
        "sleep 10", "sleep 0"
    )


def test_stalled_fetch_is_stopped_and_tried_again(
    tmp_path: Path, origin: dict[str, str]
) -> None:
    """One stalled connection costs its time limit, not the job."""
    fetch, _ = _steps("python_ci.yml")
    workspace = tmp_path / "workspace"
    result, output = _run_job(
        "python_ci.yml",
        workspace,
        origin,
        "merge_group",
        "queued",
        script=_quick(fetch["run"]),
        path=_stalling_git(tmp_path, 1),
    )
    assert result.returncode == 0, result.stderr
    assert "::warning::Fetch attempt 1 failed or stalled." in result.stdout
    assert (tmp_path / "fetches").read_text().count("x") == 2
    assert output == "applicable=true\n"


def test_scope_job_fails_when_every_fetch_stalls(
    tmp_path: Path, origin: dict[str, str]
) -> None:
    """Without the commits there is no scope: the job fails and decides nothing."""
    fetch, _ = _steps("python_ci.yml")
    workspace = tmp_path / "workspace"
    result, output = _run_job(
        "python_ci.yml",
        workspace,
        origin,
        "merge_group",
        "queued",
        script=_quick(fetch["run"]),
        path=_stalling_git(tmp_path, 3),
    )
    assert result.returncode == 1
    assert "::error::Could not fetch" in result.stdout
    assert (tmp_path / "fetches").read_text().count("x") == 3
    assert output == ""
