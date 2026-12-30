"""What main's Lean CI runs say about the projects a queue group does not check."""

import subprocess

import pytest

from lean_pool import main_status


def _run(number: int, conclusion: str, **changes: str) -> dict:
    """One finished run of main, unless the changes say otherwise."""
    return {
        "id": number,
        "conclusion": conclusion,
        "head_sha": f"commit-{number}",
        "head_branch": "main",
        "event": "push",
    } | changes


@pytest.mark.parametrize(
    ("runs", "passed", "last"),
    [
        ([_run(1, "success")], True, "commit-1"),
        ([_run(1, "success"), _run(2, "failure")], False, "commit-1"),
        ([_run(1, "success"), _run(2, "timed_out")], False, "commit-1"),
        ([_run(1, "failure"), _run(2, "success")], True, "commit-2"),
        # A run that a newer push replaced says nothing about main.
        ([_run(1, "success"), _run(2, "cancelled")], True, "commit-1"),
        ([_run(1, "failure"), _run(2, "cancelled")], False, None),
        # A dispatched full build repairs main.
        (
            [_run(1, "failure"), _run(2, "success", event="workflow_dispatch")],
            True,
            "commit-2",
        ),
        # A fork's branch can also be called main.
        ([_run(1, "failure"), _run(2, "success", event="pull_request")], False, None),
        ([_run(1, "success", head_branch="other")], False, None),
        ([], False, None),
    ],
)
def test_newest_verdict_of_main_decides(
    monkeypatch: pytest.MonkeyPatch,
    runs: list[dict],
    passed: bool,
    last: str | None,
) -> None:
    """Only a green main vouches for the projects that a queue run leaves out."""
    monkeypatch.setattr(main_status, "github_json", lambda _: {"workflow_runs": runs})
    assert main_status.passed("owner/repo") is passed
    assert main_status.last_passed("owner/repo") == last


@pytest.mark.parametrize("question", ["passed", "last-passed"])
@pytest.mark.parametrize(
    "error", [subprocess.TimeoutExpired("gh", 60), ValueError(), KeyError("event")]
)
def test_unreadable_status_is_not_a_pass(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    question: str,
    error: Exception,
) -> None:
    """Without an answer from GitHub, the queue checks the whole pool."""

    def unavailable(_: str) -> dict:
        raise error

    monkeypatch.setattr(main_status, "github_json", unavailable)
    monkeypatch.setattr("sys.argv", ["main_status", question])
    assert main_status.main() == 1
    assert capsys.readouterr().out == ""
