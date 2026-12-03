"""Check how workflows that need a privileged token follow pull request events."""

from __future__ import annotations

from pathlib import Path

import yaml

WORKFLOWS = Path(__file__).resolve().parents[2] / ".github/workflows"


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


def test_advisory_passes_the_guarded_head_to_the_worker_as_data() -> None:
    """A branch name is chosen by the pull request's author."""
    steps = _workflow("project-advisory-comment.yml")["jobs"]["comment"]["steps"]
    post = next(step for step in steps if step.get("name", "").startswith("Post "))
    assert post["env"]["HEAD_OWNER"] == (
        "${{ github.event.workflow_run.head_repository.owner.login }}"
    )
    assert post["env"]["HEAD_BRANCH"] == "${{ github.event.workflow_run.head_branch }}"
    assert post["env"]["HEAD_SHA"] == "${{ github.event.workflow_run.head_sha }}"
    script = " ".join(post["run"].split()).replace("\\ ", "")
    assert '--head "$HEAD_OWNER:$HEAD_BRANCH" --head-sha "$HEAD_SHA"' in script
    # Expressions are expanded into the script text before the shell reads it.
    for step in steps:
        assert "${{" not in step.get("run", ""), step.get("name")


def test_advisory_writers_share_a_group_per_pull_request() -> None:
    """Two runs that both find no sticky comment would each create one."""
    group = _workflow("project-advisory-comment.yml")["concurrency"]["group"]
    manual = group.index("inputs.pr_number")
    automatic = group.index("github.event.workflow_run.pull_requests[0].number")
    by_branch = group.index("github.event.workflow_run.head_branch")
    assert manual < automatic < by_branch
