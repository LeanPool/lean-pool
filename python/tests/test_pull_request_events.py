"""Check how workflows that need a privileged token follow pull request events."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest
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


ADVISORY = "project-advisory-comment.yml"
# Stands in for `uv run python -m lean_pool.pr_advisory …`: records the worker's
# arguments and answers a listing with two pull requests.
FAKE_UV = """#!/bin/sh
shift 4
printf '%s\\n' "$*" >> "$STATE/worker"
case " $* " in *" --list "*) echo "[12, 14]" ;; esac
"""


def _step(job: str, name: str) -> dict:
    """Return one named step of the advisory workflow."""
    steps = _workflow(ADVISORY)["jobs"][job]["steps"]
    return next(step for step in steps if step.get("name") == name)


def _run_step(tmp_path: Path, step: dict, event: str, **env: str) -> tuple[str, str]:
    """Run a step's script with a fake ``uv``.

    Args:
        tmp_path: Directory the step runs in.
        step: The workflow step.
        event: The event that started the run.
        **env: The step's environment, as the expressions would fill it.

    Returns:
        The worker's arguments and the step's outputs.
    """
    binaries = tmp_path / "bin"
    binaries.mkdir()
    (binaries / "uv").write_text(FAKE_UV)
    (binaries / "uv").chmod(0o755)
    outputs = tmp_path / "outputs"
    outputs.touch()
    assert set(env) == set(step["env"]) - {"GH_TOKEN"}
    subprocess.run(
        ["bash", "-c", step["run"]],
        cwd=tmp_path,
        env=os.environ
        | env
        | {
            "PATH": f"{binaries}:{os.environ['PATH']}",
            "STATE": str(tmp_path),
            "GITHUB_EVENT_NAME": event,
            "GITHUB_OUTPUT": str(outputs),
        },
        check=True,
    )
    return (tmp_path / "worker").read_text().strip(), outputs.read_text()


def test_advisory_comment_follows_the_guard_on_pull_requests() -> None:
    """The guard runs on every pull request event; the advisory needs its name."""
    guard = _workflow("content-pr-guard.yml")
    assert set(_triggers(guard)["pull_request"]["types"]) >= {
        "opened",
        "synchronize",
        "reopened",
    }
    advisory = _workflow(ADVISORY)
    assert _triggers(advisory)["workflow_run"] == {
        "workflows": [guard["name"]],
        "types": ["completed"],
    }
    # The guard also runs for merge groups and manual requests.
    condition = advisory["jobs"]["targets"]["if"]
    assert "github.event.workflow_run.event == 'pull_request'" in condition
    assert advisory["jobs"]["comment"]["needs"] == "targets"


def test_advisory_comment_runs_only_the_default_branch_code() -> None:
    """Its token may comment, so it must never check out a pull request."""
    advisory = _workflow(ADVISORY)
    assert advisory["permissions"] == {"contents": "read"}
    jobs = advisory["jobs"]
    assert jobs["targets"]["permissions"] == {
        "contents": "read",
        "pull-requests": "read",
    }
    # GitHub refuses a comment on a pull request without this permission,
    # whatever `issues` allows.
    assert jobs["comment"]["permissions"] == {
        "contents": "read",
        "pull-requests": "write",
    }
    for job in jobs.values():
        checkouts = [
            step
            for step in job["steps"]
            if str(step.get("uses", "")).startswith("actions/checkout@")
        ]
        assert len(checkouts) == 1
        assert "ref" not in checkouts[0]["with"]
        assert "repository" not in checkouts[0]["with"]
        # Expressions are expanded into the script text before the shell
        # reads it, and a branch name is chosen by the pull request's author.
        for step in job["steps"]:
            assert "${{" not in step.get("run", ""), step.get("name")


def test_every_writer_of_one_pull_request_shares_one_group() -> None:
    """Two writers that both find no sticky comment would each create one."""
    advisory = _workflow(ADVISORY)
    assert "concurrency" not in advisory
    comment = advisory["jobs"]["comment"]
    # The group names the pull request and nothing else, so a run after the
    # guard, a manual run and the daily run queue behind one another.
    assert comment["concurrency"] == {
        "group": "project-advisory-comment-${{ matrix.number }}",
        "cancel-in-progress": False,
    }
    assert comment["strategy"]["matrix"] == {
        "number": "${{ fromJSON(needs.targets.outputs.numbers) }}"
    }
    assert comment["strategy"]["fail-fast"] is False
    # An empty matrix is an error, not a job that does nothing.
    assert comment["if"] == "needs.targets.outputs.numbers != '[]'"
    outputs = advisory["jobs"]["targets"]["outputs"]
    assert outputs == {"numbers": "${{ steps.find.outputs.numbers }}"}


@pytest.mark.parametrize(
    ("event", "number", "arguments"),
    [
        ("workflow_run", "", "--list --head fork:feature/x --head-sha abc"),
        ("workflow_dispatch", "7", "--list --pr-number 7"),
        ("workflow_dispatch", "", "--list"),
        ("schedule", "", "--list"),
    ],
)
def test_targets_are_resolved_to_numbers_for_every_trigger(
    tmp_path: Path, event: str, number: str, arguments: str
) -> None:
    """The writers' groups need the numbers before any writer starts."""
    step = _step("targets", "List the pull requests")
    assert step["id"] == "find"
    assert step["env"]["HEAD_OWNER"] == (
        "${{ github.event.workflow_run.head_repository.owner.login }}"
    )
    assert step["env"]["HEAD_BRANCH"] == "${{ github.event.workflow_run.head_branch }}"
    assert step["env"]["HEAD_SHA"] == "${{ github.event.workflow_run.head_sha }}"
    head = event == "workflow_run"
    worker, outputs = _run_step(
        tmp_path,
        step,
        event,
        PR_NUMBER_FROM_INPUT=number,
        HEAD_OWNER="fork" if head else "",
        HEAD_BRANCH="feature/x" if head else "",
        HEAD_SHA="abc" if head else "",
    )
    assert worker == arguments
    assert outputs == "numbers=[12, 14]\n"


@pytest.mark.parametrize(
    ("event", "arguments"),
    [
        ("workflow_run", "--pr-number 12 --expected-head abc"),
        ("workflow_dispatch", "--pr-number 12"),
        ("schedule", "--pr-number 12"),
    ],
)
def test_a_writer_updates_one_pull_request(
    tmp_path: Path, event: str, arguments: str
) -> None:
    """After a guard run the advisory is held to the guarded commit."""
    step = _step("comment", "Post project advisory comment")
    assert step["env"]["NUMBER"] == "${{ matrix.number }}"
    assert step["env"]["HEAD_SHA"] == "${{ github.event.workflow_run.head_sha }}"
    head_sha = "abc" if event == "workflow_run" else ""
    worker, _ = _run_step(tmp_path, step, event, NUMBER="12", HEAD_SHA=head_sha)
    assert worker == arguments
