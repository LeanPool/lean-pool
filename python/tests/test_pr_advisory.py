"""Tests for PR project metadata advisory comments."""

from __future__ import annotations

import base64
import json
import subprocess

import pytest

from lean_pool import pr_advisory
from lean_pool.pr_advisory import (
    ADVISORY_MARKER,
    AdvisoryRow,
    ProjectEntry,
    UpstreamMetadata,
    fetch_upstream_metadata,
    list_open_pr_numbers,
    main,
    post_sticky_comment,
    project_changes,
    pull_requests_at_head,
    render_comment,
    update_pr_advisory,
)


def _projects_yaml(*entries: str) -> str:
    """Build a minimal projects.yml document."""
    return "projects:\n" + "\n".join(entries)


def _project(
    slug: str,
    *,
    title: str = "Demo",
    license_name: str = "MIT",
    github_repo: str = "acme/demo",
) -> str:
    """Build one YAML project entry."""
    return (
        f"  - slug: {slug}\n"
        f"    title: {title}\n"
        "    source:\n"
        f"      github_repo: {github_repo}\n"
        f"    license: {license_name}\n"
    )


def test_project_changes_finds_added_and_changed_entries() -> None:
    """Project detection compares head projects.yml with the base version."""
    base = _projects_yaml(_project("old", license_name="MIT"))
    head = _projects_yaml(
        _project("new", license_name="Apache-2.0"),
        _project("old", license_name="Apache-2.0"),
    )

    changes = project_changes(base, head)

    assert [(change.kind, change.project.slug) for change in changes] == [
        ("added", "new"),
        ("changed", "old"),
    ]


def test_render_comment_includes_marker_and_metadata_table() -> None:
    """The advisory comment is sticky and includes the requested metadata."""
    body = render_comment(
        [
            AdvisoryRow(
                project=ProjectEntry(
                    slug="demo",
                    title="Demo",
                    license="MIT",
                    github_repo="acme/demo",
                ),
                change_kind="added",
                metadata=UpstreamMetadata(
                    license="Apache-2.0",
                    last_commit_date="2026-06-20",
                    lean_version="v4.30.0",
                    url="https://github.com/acme/demo",
                ),
            )
        ]
    )

    assert body.startswith(ADVISORY_MARKER)
    assert "| `demo` | added | [acme/demo](https://github.com/acme/demo) |" in body
    assert "`Apache-2.0`" in body
    assert "`2026-06-20`" in body
    assert "`v4.30.0`" in body


def test_render_comment_handles_pr_without_project_changes() -> None:
    """Non-content PRs still get a clear advisory comment."""
    body = render_comment([])

    assert body.startswith(ADVISORY_MARKER)
    assert "No added or changed `LeanPool/projects.yml`" in body


def test_list_open_pr_numbers_does_not_filter_drafts(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The open PR listing asks GitHub for every open PR."""
    calls: list[tuple[str, ...]] = []

    def fake_run_gh(*args: str, stdin: str | None = None) -> str:
        calls.append(args)
        return "2\n3\n"

    monkeypatch.setattr(pr_advisory, "run_gh", fake_run_gh)

    assert list_open_pr_numbers("acme/pool") == [2, 3]
    assert "state=open" in calls[0][1]
    assert "--paginate" in calls[0]


def test_fetch_upstream_metadata_reads_license_commit_and_toolchain(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Upstream metadata is fetched from the source repository."""
    toolchain = base64.b64encode(b"leanprover/lean4:v4.30.0\n").decode()

    responses = {
        "repos/acme/demo": {
            "default_branch": "main",
            "html_url": "https://github.com/acme/demo",
            "license": {"spdx_id": "Apache-2.0"},
        },
        "repos/acme/demo/commits/main": {
            "commit": {"committer": {"date": "2026-06-20T12:00:00Z"}}
        },
        "repos/acme/demo/contents/lean-toolchain?ref=main": {
            "encoding": "base64",
            "content": toolchain,
        },
    }

    def fake_run_gh(*args: str, stdin: str | None = None) -> str:
        return json.dumps(responses[args[1]])

    monkeypatch.setattr(pr_advisory, "run_gh", fake_run_gh)

    metadata = fetch_upstream_metadata("acme/demo")

    assert metadata.license == "Apache-2.0"
    assert metadata.last_commit_date == "2026-06-20"
    assert metadata.lean_version == "v4.30.0"


def test_fetch_upstream_metadata_reports_unknown_missing_source_fields(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Missing source-repo metadata is reported as unknown."""

    def fake_run_gh(*args: str, stdin: str | None = None) -> str:
        endpoint = args[1]
        if endpoint == "repos/acme/demo":
            return json.dumps(
                {
                    "default_branch": "main",
                    "html_url": "https://github.com/acme/demo",
                    "license": None,
                }
            )
        raise subprocess.CalledProcessError(1, ["gh", *args])

    monkeypatch.setattr(pr_advisory, "run_gh", fake_run_gh)

    metadata = fetch_upstream_metadata("acme/demo")

    assert metadata.license == "unknown"
    assert metadata.last_commit_date == "unknown"
    assert metadata.lean_version == "unknown"


def test_post_sticky_comment_updates_existing_comment(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A rerun updates the existing marker comment instead of posting a new one."""
    calls: list[tuple[tuple[str, ...], str | None]] = []
    existing = {"id": 99, "body": f"{ADVISORY_MARKER}\nold"}

    def fake_run_gh(*args: str, stdin: str | None = None) -> str:
        calls.append((args, stdin))
        if "comments?per_page=100" in args[1]:
            return json.dumps(existing) + "\n"
        return "{}"

    monkeypatch.setattr(pr_advisory, "run_gh", fake_run_gh)

    action = post_sticky_comment("acme/pool", 7, f"{ADVISORY_MARKER}\nnew")

    assert action == "updated"
    assert calls[1][0][:3] == ("api", "-X", "PATCH")
    assert json.loads(calls[1][1] or "{}")["body"].endswith("new")


def test_update_pr_advisory_skips_pr_without_project_changes(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """PRs without project metadata changes do not need a sticky comment."""
    posted = False

    def fake_rows(
        repo_full_name: str,
        pr_number: int,
        *,
        metadata_cache: dict[str, UpstreamMetadata] | None = None,
    ) -> list[AdvisoryRow]:
        assert repo_full_name == "acme/pool"
        assert pr_number == 7
        return []

    def fake_post(*args: object, **kwargs: object) -> str:
        nonlocal posted
        posted = True
        return "created"

    monkeypatch.setattr(pr_advisory, "advisory_rows_for_pr", fake_rows)
    monkeypatch.setattr(pr_advisory, "post_sticky_comment", fake_post)

    action = update_pr_advisory("acme/pool", 7)

    assert action == "skipped"
    assert not posted


def test_main_treats_comment_post_failure_as_nonblocking(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """GitHub comment-write failures should not fail the advisory workflow."""

    def fake_update(
        repo_full_name: str,
        pr_number: int,
        *,
        metadata_cache: dict[str, UpstreamMetadata] | None = None,
        dry_run: bool = False,
        expected_head: str | None = None,
    ) -> str:
        assert repo_full_name == "acme/pool"
        assert pr_number == 7
        assert not dry_run
        assert expected_head is None
        raise subprocess.CalledProcessError(
            1,
            ["gh", "api"],
            stderr="Resource not accessible by integration\n",
        )

    monkeypatch.setattr(pr_advisory, "update_pr_advisory", fake_update)

    assert main(["--repo", "acme/pool", "--pr-number", "7"]) == 0

    captured = capsys.readouterr()
    assert "PR #7: comment-failed" in captured.out
    assert "continuing because this workflow is non-blocking" in captured.err
    assert "Resource not accessible by integration" in captured.err


def test_pull_requests_at_head_keeps_every_open_one_at_the_commit(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """One branch can have a pull request per base; each gets its own advisory."""
    calls: list[tuple[str, ...]] = []

    def fake_run_gh(*args: str, stdin: str | None = None) -> str:
        calls.append(args)
        return "12 abc\n13 old\n14 abc\n"

    monkeypatch.setattr(pr_advisory, "run_gh", fake_run_gh)

    numbers = pull_requests_at_head("acme/pool", "fork:feature/x&state=closed", "abc")

    assert numbers == [12, 14]
    (call,) = calls
    assert call[:4] == ("api", "--method", "GET", "repos/acme/pool/pulls")
    # The branch name is one field of the query, never part of the address.
    assert "head=fork:feature/x&state=closed" in call
    assert "state=open" in call


def _advisory_with_states(
    monkeypatch: pytest.MonkeyPatch, states: list[bool]
) -> tuple[str, list[str]]:
    """Update pull request 7 for commit ``abc`` while its state changes.

    Args:
        monkeypatch: Fixture that replaces the worker's GitHub calls.
        states: Whether the pull request is open at ``abc`` at each check.

    Returns:
        The reported action and the steps the worker took, in order.
    """
    steps: list[str] = []
    answers = iter(states)

    def fake_is_open_at(repo_full_name: str, pr_number: int, head_sha: str) -> bool:
        assert (repo_full_name, pr_number, head_sha) == ("acme/pool", 7, "abc")
        steps.append("check")
        return next(answers)

    def fake_rows(*args: object, **kwargs: object) -> list[AdvisoryRow]:
        steps.append("render")
        project = ProjectEntry("demo", "Demo", "MIT", "acme/demo")
        metadata = UpstreamMetadata("MIT", "2026-12-01", "v4.36.0")
        return [AdvisoryRow(project, "added", metadata)]

    def fake_post(*args: object, **kwargs: object) -> str:
        steps.append("post")
        return "created"

    monkeypatch.setattr(pr_advisory, "is_open_at", fake_is_open_at)
    monkeypatch.setattr(pr_advisory, "advisory_rows_for_pr", fake_rows)
    monkeypatch.setattr(pr_advisory, "post_sticky_comment", fake_post)
    return update_pr_advisory("acme/pool", 7, expected_head="abc"), steps


def test_advisory_for_a_commit_is_checked_before_rendering_and_before_posting(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The pull request stayed open at the commit throughout."""
    action, steps = _advisory_with_states(monkeypatch, [True, True])
    assert action == "created"
    assert steps == ["check", "render", "check", "post"]


def test_advisory_skips_a_pull_request_that_left_the_commit(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """It was closed or pushed to before the worker started."""
    action, steps = _advisory_with_states(monkeypatch, [False])
    assert action == "stale"
    assert steps == ["check"]


def test_advisory_is_not_posted_when_the_commit_changes_while_rendering(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The newer push starts its own run, which posts for the new commit."""
    action, steps = _advisory_with_states(monkeypatch, [True, False])
    assert action == "stale"
    assert steps == ["check", "render", "check"]


def test_main_updates_every_pull_request_at_the_head(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """The run of one pull request's guard covers its siblings on other bases."""
    updated: list[tuple[int, str | None]] = []

    def fake_at_head(repo_full_name: str, head: str, head_sha: str) -> list[int]:
        assert (repo_full_name, head, head_sha) == ("acme/pool", "fork:x", "abc")
        return [12, 14]

    def fake_update(
        repo_full_name: str,
        pr_number: int,
        *,
        metadata_cache: dict[str, UpstreamMetadata] | None = None,
        dry_run: bool = False,
        expected_head: str | None = None,
    ) -> str:
        updated.append((pr_number, expected_head))
        return "updated"

    monkeypatch.setattr(pr_advisory, "pull_requests_at_head", fake_at_head)
    monkeypatch.setattr(pr_advisory, "update_pr_advisory", fake_update)

    arguments = ["--repo", "acme/pool", "--head", "fork:x", "--head-sha", "abc"]
    assert main(arguments) == 0

    assert updated == [(12, "abc"), (14, "abc")]
    assert "PR #14: updated" in capsys.readouterr().out


def test_main_posts_nothing_when_no_pull_request_is_at_the_head(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """A closed pull request or a newer push must not fall back to every open PR."""

    def fail(*args: object, **kwargs: object) -> list[int]:
        raise AssertionError("must not list or update other pull requests")

    monkeypatch.setattr(pr_advisory, "pull_requests_at_head", lambda *_: [])
    monkeypatch.setattr(pr_advisory, "list_open_pr_numbers", fail)
    monkeypatch.setattr(pr_advisory, "update_pr_advisory", fail)

    arguments = ["--repo", "acme/pool", "--head", "fork:x", "--head-sha", "abc"]
    assert main(arguments) == 0
    assert "No open PR from fork:x is at abc." in capsys.readouterr().out


@pytest.mark.parametrize(
    "arguments",
    [
        ["--head", "fork:x"],
        ["--head-sha", "abc"],
        ["--head", "fork:x", "--head-sha", "abc", "--pr-number", "7"],
    ],
)
def test_main_rejects_half_a_head_or_a_head_with_numbers(
    arguments: list[str],
) -> None:
    """Either form alone would update pull requests the caller did not mean."""
    with pytest.raises(SystemExit):
        main(["--repo", "acme/pool", *arguments])
