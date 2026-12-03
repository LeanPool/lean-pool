"""Check how workflows that need a privileged token follow pull request events."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest
import yaml

WORKFLOWS = Path(__file__).resolve().parents[2] / ".github/workflows"
FAKE_GH = """#!/bin/sh
printf '%s\\n' "$@" > arguments
printf '%s' "$FAKE_NUMBER"
exit "$FAKE_STATUS"
"""


def _workflow(name: str) -> dict:
    """Load a workflow."""
    return yaml.safe_load((WORKFLOWS / name).read_text())


def _triggers(workflow: dict) -> dict | list | str:
    """Return a workflow's triggers; YAML reads an unquoted ``on`` as ``True``."""
    return workflow[True] if True in workflow else workflow["on"]


def test_no_workflow_uses_pull_request_target() -> None:
    """GitHub blocks the event on public repositories: every run fails to start."""
    for path in sorted(WORKFLOWS.glob("*.yml")):
        triggers = _triggers(_workflow(path.name))
        names = triggers if isinstance(triggers, (dict, list)) else [triggers]
        assert "pull_request_target" not in names, path.name


def test_advisory_comment_follows_the_guard_on_pull_requests() -> None:
    """The guard runs on every pull request event; the advisory needs its name."""
    guard = _workflow("content-pr-guard.yml")
    assert set(_triggers(guard)["pull_request"]["types"]) >= {
        "opened",
        "synchronize",
        "reopened",
    }
    advisory = _workflow("project-advisory-comment.yml")
    assert _triggers(advisory)["workflow_run"] == {
        "workflows": [guard["name"]],
        "types": ["completed"],
    }
    job = advisory["jobs"]["comment"]
    # The guard also runs for merge groups and manual requests.
    assert "github.event.workflow_run.event == 'pull_request'" in job["if"]


def test_advisory_comment_runs_only_the_default_branch_code() -> None:
    """Its token may comment, so it must never check out a pull request."""
    advisory = _workflow("project-advisory-comment.yml")
    assert advisory["permissions"] == {
        "contents": "read",
        "issues": "write",
        "pull-requests": "read",
    }
    checkouts = [
        step
        for step in advisory["jobs"]["comment"]["steps"]
        if str(step.get("uses", "")).startswith("actions/checkout@")
    ]
    assert len(checkouts) == 1
    assert "ref" not in checkouts[0]["with"]
    assert "repository" not in checkouts[0]["with"]


def _find(tmp_path: Path, number: str, status: int = 0) -> tuple[int, str, list[str]]:
    """Run the lookup step with a fake ``gh``.

    Args:
        tmp_path: Directory the step runs in.
        number: What the pull request query prints.
        status: Exit status of the query.

    Returns:
        The step's exit status, its outputs and the query's arguments.
    """
    steps = _workflow("project-advisory-comment.yml")["jobs"]["comment"]["steps"]
    step = next(step for step in steps if step.get("id") == "pull")
    assert step["if"] == "github.event_name == 'workflow_run'"
    binaries = tmp_path / "bin"
    binaries.mkdir()
    (binaries / "gh").write_text(FAKE_GH)
    (binaries / "gh").chmod(0o755)
    outputs = tmp_path / "outputs"
    outputs.touch()
    result = subprocess.run(
        ["bash", "-c", step["run"]],
        cwd=tmp_path,
        env=os.environ
        | {
            "PATH": f"{binaries}:{os.environ['PATH']}",
            "GITHUB_REPOSITORY": "LeanPool/lean-pool",
            "GITHUB_OUTPUT": str(outputs),
            "HEAD_OWNER": "someone",
            "HEAD_BRANCH": "feature/x&state=closed",
            "HEAD_SHA": "abc123",
            "FAKE_NUMBER": number,
            "FAKE_STATUS": str(status),
        },
        check=False,
    )
    arguments = (tmp_path / "arguments").read_text().splitlines()
    return result.returncode, outputs.read_text(), arguments


def test_lookup_names_the_open_pull_request_at_the_guarded_commit(
    tmp_path: Path,
) -> None:
    """The branch name is passed as one field, never spliced into the address."""
    status, outputs, arguments = _find(tmp_path, "1234")
    assert status == 0
    assert outputs == "number=1234\n"
    assert "repos/LeanPool/lean-pool/pulls" in arguments
    assert "head=someone:feature/x&state=closed" in arguments
    assert "state=open" in arguments
    assert any("env.HEAD_SHA" in argument for argument in arguments)


@pytest.mark.parametrize("number", ["", "null", "12 34", "x"])
def test_lookup_posts_nothing_without_one_pull_request(
    tmp_path: Path, number: str
) -> None:
    """A closed pull request or a newer push leaves nothing to comment on."""
    status, outputs, _ = _find(tmp_path, number)
    assert status == 0
    assert outputs == ""


def test_failed_lookup_fails_the_run(tmp_path: Path) -> None:
    """A failed request must show, not pass as a pull request that is gone."""
    status, outputs, _ = _find(tmp_path, "", status=1)
    assert status != 0
    assert outputs == ""
