"""Tests for sticky pull request advisory comments."""

from __future__ import annotations

import base64
import json
import os
import subprocess
from pathlib import Path
from zipfile import ZipFile

import pytest
import yaml

from lean_pool import pr_advisory
from lean_pool.pr_advisory import (
    ADVISORY_AUTHOR,
    ADVISORY_MARKER,
    AdvisoryRow,
    ProjectEntry,
    PullRequestRef,
    StalePullRequestError,
    UpstreamMetadata,
    advisory_rows_for_pr,
    fetch_upstream_metadata,
    list_open_pr_numbers,
    main,
    post_sticky_comment,
    project_changes,
    pull_requests_at_head,
    render_comment,
    update_pr_advisory,
)
from lean_pool.registry import RemoteRegistryError


@pytest.mark.parametrize(
    ("workflow_name", "job", "step_name"),
    [
        ("proof-profile.yml", "report", "Post sticky PR comment (writable-token runs)"),
        (
            "proof-profile-comment.yml",
            "comment",
            "Post sticky PR comment with profile",
        ),
    ],
)
@pytest.mark.parametrize("tag_first", [False, True], ids=["marker-first", "tag-first"])
def test_proof_profile_updates_the_actions_comment_across_versions(
    tmp_path: Path, workflow_name: str, job: str, step_name: str, tag_first: bool
) -> None:
    """Both publishers update the bot's comment and keep it visible to older readers."""
    marker = "<!-- proof-profile-comment -->"
    job_label = "[job:proof-profile]"
    prefix = f"{job_label}\n\n{marker}" if tag_first else marker
    foreign_comment = {"id": 41, "user": {"id": 17}, "body": prefix}
    profile_comment = {"id": 42, "user": {"id": 41898282}, "body": prefix}
    (tmp_path / "comments.json").write_text(
        json.dumps([[foreign_comment], [profile_comment]])
    )
    (tmp_path / "proof-profile.md").write_text("New profile\n")
    with ZipFile(tmp_path / "artifact.zip", "w") as archive:
        archive.write(tmp_path / "proof-profile.md", "proof-profile.md")
        archive.writestr("proof-profile-pr.txt", "7\n")
    fake_gh = tmp_path / "gh"
    fake_gh.write_text(
        r"""#!/bin/sh
case "$*" in
  'api repos/acme/pool/actions/artifacts/1/zip') cat artifact.zip ;;
  'api repos/acme/pool/issues/7/comments?per_page=100 --paginate --slurp')
    cat comments.json ;;
  'api -X PATCH repos/acme/pool/issues/comments/42 --input -') cat > updated.json ;;
  *) printf 'Unexpected GitHub command: %s\n' "$*" >&2; exit 1 ;;
esac
"""
    )
    fake_gh.chmod(0o755)

    workflows = Path(__file__).resolve().parents[2] / ".github/workflows"
    workflow = yaml.safe_load((workflows / workflow_name).read_text())
    step = next(
        step for step in workflow["jobs"][job]["steps"] if step.get("name") == step_name
    )
    subprocess.run(
        ["bash", "-c", step["run"]],
        cwd=tmp_path,
        env={
            **os.environ,
            "PATH": f"{tmp_path}{os.pathsep}{os.environ['PATH']}",
            "ARTIFACT_ID": "1",
            "PR_NUMBER": "7",
            "REPO": "acme/pool",
        },
        check=True,
    )
    body = json.loads((tmp_path / "updated.json").read_text())["body"]
    assert body == f"{marker}\n{job_label}\n\nNew profile\n"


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

    assert body.startswith(f"[job:project-advisory]\n\n{ADVISORY_MARKER}")
    assert "| `demo` | added | [acme/demo](https://github.com/acme/demo) |" in body
    assert "`Apache-2.0`" in body
    assert "`2026-06-20`" in body
    assert "`v4.30.0`" in body


def test_render_comment_handles_pr_without_project_changes() -> None:
    """Non-content PRs still get a clear advisory comment."""
    body = render_comment([])

    assert body.startswith(f"[job:project-advisory]\n\n{ADVISORY_MARKER}")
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
    existing = {
        "id": 99,
        "body": f"{ADVISORY_MARKER}\nold",
        "user": {"login": ADVISORY_AUTHOR},
    }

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
        expected_head: str | None = None,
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


def test_main_reports_a_refused_comment_after_trying_every_pull_request(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """A run whose comments are refused must fail, after the other pull requests."""
    updated: list[int] = []

    def fake_update(
        repo_full_name: str,
        pr_number: int,
        *,
        metadata_cache: dict[str, UpstreamMetadata] | None = None,
        dry_run: bool = False,
        expected_head: str | None = None,
    ) -> str:
        assert repo_full_name == "acme/pool"
        assert not dry_run
        assert expected_head is None
        updated.append(pr_number)
        if pr_number == 7:
            raise subprocess.CalledProcessError(
                1,
                ["gh", "api"],
                stderr="Resource not accessible by integration\n",
            )
        return "updated"

    monkeypatch.setattr(pr_advisory, "update_pr_advisory", fake_update)

    arguments = ["--repo", "acme/pool", "--pr-number", "7", "--pr-number", "8"]
    assert main(arguments) == 1

    assert updated == [7, 8]
    captured = capsys.readouterr()
    assert "PR #7: comment-failed" in captured.out
    assert "PR #8: updated" in captured.out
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


def _pull_request(state: str, head_sha: str) -> PullRequestRef:
    """A pull request as the worker reads it."""
    return PullRequestRef(7, "acme/pool", "base", "fork/pool", head_sha, state)


@pytest.mark.parametrize(
    ("state", "head_sha"), [("closed", "abc"), ("open", "new"), ("closed", "new")]
)
def test_rows_are_not_built_from_a_pull_request_that_left_the_commit(
    monkeypatch: pytest.MonkeyPatch, state: str, head_sha: str
) -> None:
    """The read that the rows come from is the one that is checked."""

    def fail(*args: object, **kwargs: object) -> str:
        raise AssertionError("must not read the files of a stale pull request")

    monkeypatch.setattr(
        pr_advisory, "_fetch_pr_ref", lambda *_: _pull_request(state, head_sha)
    )
    monkeypatch.setattr(pr_advisory, "remote_text", fail)

    with pytest.raises(StalePullRequestError):
        advisory_rows_for_pr("acme/pool", 7, expected_head="abc")


def test_rows_are_built_from_the_pull_request_at_the_commit(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """An open pull request at the expected commit is rendered from that read."""
    read: list[tuple[str, str]] = []

    def fake_remote_text(repo: str, sha: str, fetch: object) -> str:
        read.append((repo, sha))
        return _projects_yaml()

    monkeypatch.setattr(
        pr_advisory, "_fetch_pr_ref", lambda *_: _pull_request("open", "abc")
    )
    monkeypatch.setattr(pr_advisory, "remote_text", fake_remote_text)

    assert advisory_rows_for_pr("acme/pool", 7, expected_head="abc") == []
    assert read == [("acme/pool", "base"), ("fork/pool", "abc")]


@pytest.mark.parametrize(
    "error",
    [
        yaml.scanner.ScannerError(problem="mapping values are not allowed here"),
        ValueError("duplicate YAML field: title"),
        ValueError("a.yaml: filename must match the project slug"),
    ],
)
def test_invalid_card_at_the_head_is_named_and_not_a_failure(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    error: Exception,
) -> None:
    """The required checks report a bad card; the advisory run must not crash on it."""

    def fake_remote_text(repo: str, sha: str, fetch: object) -> str:
        if sha == "abc":
            raise error
        return _projects_yaml()

    monkeypatch.setattr(
        pr_advisory, "_fetch_pr_ref", lambda *_: _pull_request("open", "abc")
    )
    monkeypatch.setattr(pr_advisory, "remote_text", fake_remote_text)

    assert main(["--repo", "acme/pool", "--pr-number", "7"]) == 0
    printed = capsys.readouterr().out
    assert "PR #7: its project cards cannot be read:" in printed
    assert "PR #7: invalid-card" in printed


@pytest.mark.parametrize(
    "head_text",
    [
        "projects:\n- slug: a\n  title: Bounds: a survey\n",
        "projects:\n- slug: a\n  [metadata]: present\n",
    ],
)
def test_invalid_legacy_registry_at_the_head_does_not_stop_the_batch(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    head_text: str,
) -> None:
    """A legacy registry arrives unparsed; the next pull request still runs."""

    def fake_remote_text(repo: str, sha: str, fetch: object) -> str:
        return head_text if sha == "abc" else _projects_yaml()

    def fake_pr_ref(repo: str, number: int) -> PullRequestRef:
        head = "abc" if number == 7 else "other"
        return PullRequestRef(number, "acme/pool", "base", "fork/pool", head)

    monkeypatch.setattr(pr_advisory, "_fetch_pr_ref", fake_pr_ref)
    monkeypatch.setattr(pr_advisory, "remote_text", fake_remote_text)

    arguments = ["--repo", "acme/pool", "--pr-number", "7", "--pr-number", "8"]
    assert main(arguments) == 0
    printed = capsys.readouterr().out
    assert "PR #7: invalid-card" in printed
    assert "PR #8: skipped" in printed


@pytest.mark.parametrize(
    ("answer", "action", "status"),
    [
        # Not JSON: nothing is known about the pull request's registry.
        ("<html>Bad Gateway</html>", "comment-failed", 1),
        # Not base64 in a base64 field: the same.
        (json.dumps({"encoding": "base64", "content": "%%%"}), "comment-failed", 1),
        # Text that is not even ASCII raises a plain ValueError in the decoder.
        (
            json.dumps({"encoding": "base64", "content": "caf\u00e9"}),
            "comment-failed",
            1,
        ),
        # A file that is not UTF-8 is what the pull request contains.
        (
            json.dumps(
                {"encoding": "base64", "content": base64.b64encode(b"\xff").decode()}
            ),
            "invalid-card",
            0,
        ),
    ],
)
def test_unreadable_legacy_lookup_at_the_head_is_classified_at_the_read(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    answer: str,
    action: str,
    status: int,
) -> None:
    """Only a confirmed content error may end as a successful invalid-card run."""

    def fake_run_gh(*args: str, stdin: str | None = None) -> str:
        endpoint = args[1]
        if "contents/LeanPool/projects.yml?ref=abc" in endpoint:
            return answer
        if "contents/" in endpoint:
            return json.dumps(
                {
                    "encoding": "base64",
                    "content": base64.b64encode(_projects_yaml().encode()).decode(),
                }
            )
        raise AssertionError(f"unexpected gh call: {args}")

    def fake_pr_ref(repo: str, number: int) -> PullRequestRef:
        head = "abc" if number == 7 else "other"
        return PullRequestRef(number, "acme/pool", "base", "fork/pool", head)

    monkeypatch.setattr(pr_advisory, "_fetch_pr_ref", fake_pr_ref)
    monkeypatch.setattr(pr_advisory, "run_gh", fake_run_gh)

    arguments = ["--repo", "acme/pool", "--pr-number", "7", "--pr-number", "8"]
    assert main(arguments) == status
    printed = capsys.readouterr().out
    assert f"PR #7: {action}" in printed
    assert "PR #8: skipped" in printed


@pytest.mark.parametrize(
    "error",
    [
        RemoteRegistryError("GitHub registry tree is unavailable"),
        subprocess.CalledProcessError(
            1, ["gh", "api", "graphql"], stderr="gh: HTTP 502"
        ),
        subprocess.TimeoutExpired(["gh", "api", "graphql"], 60),
    ],
)
@pytest.mark.parametrize("failing", ["base", "abc"])
def test_unread_registry_fails_the_run_after_the_other_pull_requests(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    error: Exception,
    failing: str,
) -> None:
    """GitHub not answering is a failure to see, never a skipped advisory."""

    def fake_remote_text(repo: str, sha: str, fetch: object) -> str:
        if sha == failing:
            raise error
        return _projects_yaml()

    def fake_pr_ref(repo: str, number: int) -> PullRequestRef:
        head = "abc" if number == 7 else "other"
        base = "base" if number == 7 else "other-base"
        return PullRequestRef(number, "acme/pool", base, "fork/pool", head)

    monkeypatch.setattr(pr_advisory, "_fetch_pr_ref", fake_pr_ref)
    monkeypatch.setattr(pr_advisory, "remote_text", fake_remote_text)

    arguments = ["--repo", "acme/pool", "--pr-number", "7", "--pr-number", "8"]
    assert main(arguments) == 1
    printed = capsys.readouterr().out
    assert "PR #7: comment-failed" in printed
    assert "PR #8: skipped" in printed


def test_invalid_registry_at_the_base_is_not_blamed_on_the_pull_request(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Only the pull request's own commit can make its cards invalid."""

    def fake_remote_text(repo: str, sha: str, fetch: object) -> str:
        raise ValueError("duplicate YAML field: title")

    monkeypatch.setattr(
        pr_advisory, "_fetch_pr_ref", lambda *_: _pull_request("open", "abc")
    )
    monkeypatch.setattr(pr_advisory, "remote_text", fake_remote_text)

    with pytest.raises(ValueError, match="duplicate YAML field"):
        advisory_rows_for_pr("acme/pool", 7, expected_head="abc")


def _post_for_commit(
    monkeypatch: pytest.MonkeyPatch, existing: dict | None, still_there: bool
) -> tuple[str, list[str]]:
    """Post a body for commit ``abc`` and record the order of the requests.

    Args:
        monkeypatch: Fixture that replaces the worker's GitHub calls.
        existing: The sticky comment already on the pull request, if any.
        still_there: Whether the pull request is open at ``abc`` when asked.

    Returns:
        The reported action and the requests, in order.
    """
    steps: list[str] = []

    def fake_find(repo_full_name: str, pr_number: int) -> dict | None:
        steps.append("find comment")
        return existing

    def fake_is_open_at(repo_full_name: str, pr_number: int, head_sha: str) -> bool:
        assert (repo_full_name, pr_number, head_sha) == ("acme/pool", 7, "abc")
        steps.append("read pull request")
        return still_there

    def fake_run_gh(*args: str, stdin: str | None = None) -> str:
        steps.append(f"write {args[2]}")
        return "{}"

    monkeypatch.setattr(pr_advisory, "_find_existing_comment", fake_find)
    monkeypatch.setattr(pr_advisory, "is_open_at", fake_is_open_at)
    monkeypatch.setattr(pr_advisory, "run_gh", fake_run_gh)
    body = f"{ADVISORY_MARKER}\nnew"
    return post_sticky_comment("acme/pool", 7, body, expected_head="abc"), steps


@pytest.mark.parametrize(
    ("existing", "action", "write"),
    [
        (None, "created", "write POST"),
        ({"id": 99, "body": f"{ADVISORY_MARKER}\nold"}, "updated", "write PATCH"),
    ],
)
def test_the_pull_request_is_read_between_the_comment_lookup_and_the_write(
    monkeypatch: pytest.MonkeyPatch, existing: dict | None, action: str, write: str
) -> None:
    """Nothing but the write follows the last look at the pull request."""
    assert _post_for_commit(monkeypatch, existing, still_there=True) == (
        action,
        ["find comment", "read pull request", write],
    )


@pytest.mark.parametrize(
    "existing", [None, {"id": 99, "body": f"{ADVISORY_MARKER}\nold"}]
)
def test_nothing_is_written_once_the_pull_request_left_the_commit(
    monkeypatch: pytest.MonkeyPatch, existing: dict | None
) -> None:
    """The newer push starts its own run, which writes for the new commit."""
    assert _post_for_commit(monkeypatch, existing, still_there=False) == (
        "stale",
        ["find comment", "read pull request"],
    )


def test_update_carries_the_commit_into_the_rows_and_the_write(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Both halves of the worker hold the advisory to the same commit."""
    seen: dict[str, object] = {}

    def fake_rows(*args: object, **kwargs: object) -> list[AdvisoryRow]:
        seen["rows"] = kwargs["expected_head"]
        project = ProjectEntry("demo", "Demo", "MIT", "acme/demo")
        metadata = UpstreamMetadata("MIT", "2026-12-01", "v4.36.0")
        return [AdvisoryRow(project, "added", metadata)]

    def fake_post(*args: object, **kwargs: object) -> str:
        seen["post"] = kwargs["expected_head"]
        return "created"

    monkeypatch.setattr(pr_advisory, "advisory_rows_for_pr", fake_rows)
    monkeypatch.setattr(pr_advisory, "post_sticky_comment", fake_post)

    assert update_pr_advisory("acme/pool", 7, expected_head="abc") == "created"
    assert seen == {"rows": "abc", "post": "abc"}


def test_update_reports_a_stale_pull_request_without_posting(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A pull request that left the commit is not an error."""

    def stale(*args: object, **kwargs: object) -> list[AdvisoryRow]:
        raise StalePullRequestError(7)

    def fail(*args: object, **kwargs: object) -> str:
        raise AssertionError("must not post for a stale pull request")

    monkeypatch.setattr(pr_advisory, "advisory_rows_for_pr", stale)
    monkeypatch.setattr(pr_advisory, "post_sticky_comment", fail)

    assert update_pr_advisory("acme/pool", 7, expected_head="abc") == "stale"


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


@pytest.mark.parametrize(
    ("arguments", "numbers"),
    [
        (["--head", "fork:x", "--head-sha", "abc"], [12, 14]),
        (["--pr-number", "7"], [7]),
        ([], [3, 5]),
    ],
)
def test_list_prints_the_targets_and_posts_nothing(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    arguments: list[str],
    numbers: list[int],
) -> None:
    """The workflow gives each listed pull request its own serialized writer."""

    def fail(*args: object, **kwargs: object) -> str:
        raise AssertionError("listing must not post")

    monkeypatch.delenv("PR_NUMBER", raising=False)
    monkeypatch.setattr(pr_advisory, "pull_requests_at_head", lambda *_: [12, 14])
    monkeypatch.setattr(pr_advisory, "list_open_pr_numbers", lambda _: [3, 5])
    monkeypatch.setattr(pr_advisory, "update_pr_advisory", fail)

    assert main(["--repo", "acme/pool", "--list", *arguments]) == 0
    assert json.loads(capsys.readouterr().out) == numbers


def test_list_prints_an_empty_list_when_nothing_matches(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """The workflow compares the output with ``[]`` to skip the writers."""
    monkeypatch.setattr(pr_advisory, "pull_requests_at_head", lambda *_: [])

    arguments = ["--list", "--head", "fork:x", "--head-sha", "abc"]
    assert main(["--repo", "acme/pool", *arguments]) == 0
    assert capsys.readouterr().out == "[]\n"


def test_main_holds_a_numbered_pull_request_to_the_expected_head(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A writer started after a guard run posts only for the guarded commit."""
    seen: list[tuple[int, str | None]] = []

    def fake_update(repo_full_name: str, pr_number: int, **kwargs: object) -> str:
        seen.append((pr_number, kwargs["expected_head"]))
        return "stale"

    monkeypatch.setattr(pr_advisory, "update_pr_advisory", fake_update)

    arguments = ["--pr-number", "7", "--expected-head", "abc"]
    assert main(["--repo", "acme/pool", *arguments]) == 0
    assert seen == [(7, "abc")]
    with pytest.raises(SystemExit):
        main(["--repo", "acme/pool", "--expected-head", "abc"])


@pytest.mark.parametrize("author", ["someone", "Vilin97", None])
def test_a_marker_in_someone_elses_comment_is_not_the_sticky_comment(
    monkeypatch: pytest.MonkeyPatch, author: str | None
) -> None:
    """The writer must neither edit that comment nor be kept from posting by it."""
    calls: list[tuple[str, ...]] = []
    foreign = {
        "id": 98,
        "body": f"{ADVISORY_MARKER}\ntheirs",
        "user": {"login": author} if author else None,
    }

    def fake_run_gh(*args: str, stdin: str | None = None) -> str:
        calls.append(args)
        if "comments?per_page=100" in args[1]:
            return json.dumps(foreign) + "\n"
        return "{}"

    monkeypatch.setattr(pr_advisory, "run_gh", fake_run_gh)

    action = post_sticky_comment("acme/pool", 7, f"{ADVISORY_MARKER}\nnew")

    assert action == "created"
    assert calls[1][:4] == ("api", "-X", "POST", "repos/acme/pool/issues/7/comments")
    assert not any(
        "issues/comments/98" in argument for call in calls for argument in call
    )


@pytest.mark.parametrize("job_prefix", ["", "[job:project-advisory]\n\n"])
def test_the_writers_own_comment_is_found_after_someone_elses(
    monkeypatch: pytest.MonkeyPatch, job_prefix: str
) -> None:
    """An earlier comment with the marker does not hide the sticky one."""
    comments = [
        {"id": 98, "body": f"{ADVISORY_MARKER}\ntheirs", "user": {"login": "x"}},
        {
            "id": 99,
            "body": f"{job_prefix}{ADVISORY_MARKER}\nold",
            "user": {"login": ADVISORY_AUTHOR},
        },
    ]
    calls: list[tuple[str, ...]] = []

    def fake_run_gh(*args: str, stdin: str | None = None) -> str:
        calls.append(args)
        if "comments?per_page=100" in args[1]:
            return "\n".join(json.dumps(comment) for comment in comments) + "\n"
        return "{}"

    monkeypatch.setattr(pr_advisory, "run_gh", fake_run_gh)

    assert post_sticky_comment("acme/pool", 7, f"{ADVISORY_MARKER}\nnew") == "updated"
    assert calls[1][:4] == ("api", "-X", "PATCH", "repos/acme/pool/issues/comments/99")
