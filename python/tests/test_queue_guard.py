"""Verify a queue batch preserves each constituent PR's separation gate."""

import subprocess
from pathlib import Path

import pytest

from lean_pool import queue_guard
from lean_pool.queue_guard import FileChange, challenge_migration, separation_errors


def test_separate_content_and_infrastructure_prs_can_share_batch(
    tmp_path: Path,
) -> None:
    """Two individually valid PRs stay valid when tested against each other."""

    def git(*args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=tmp_path, text=True).strip()

    git("init")
    git("config", "user.email", "test@example.org")
    git("config", "user.name", "Test")
    (tmp_path / "README.md").write_text("base")
    git("add", ".")
    git("commit", "-m", "base")
    base = git("rev-parse", "HEAD")
    (tmp_path / "LeanPool/projects").mkdir(parents=True)
    (tmp_path / "LeanPool/projects/a.yaml").write_text("slug: a")
    git("add", ".")
    git("commit", "-m", "content PR")
    (tmp_path / "README.md").write_text("documentation")
    git("add", ".")
    git("commit", "-m", "infrastructure PR")
    commits = queue_guard.queue_commits(tmp_path, base, "HEAD")
    changes = [
        list(queue_guard.changed_files(tmp_path, f"{commit}^", commit))
        for commit in commits
    ]
    assert len(changes) == 2
    assert all(not separation_errors(paths) for paths in changes)
    assert separation_errors([path for paths in changes for path in paths])


def test_challenge_migration_exception_expires_and_has_exact_scope() -> None:
    """Only the introduction of the reserved pairs can mix with their tooling."""
    paths = [
        "LeanPool/A/Challenge.lean",
        "LeanPool/A/Submission.lean",
        "scripts/ci/LeanPoolLinters/Challenge.lean",
        "python/lean_pool/quality.py",
    ]
    assert not separation_errors(paths, base_has_marker=False)
    assert separation_errors(paths)
    assert separation_errors(paths[1:], base_has_marker=False)
    assert separation_errors(paths + ["python/other.py"], base_has_marker=False)
    assert separation_errors(paths + ["LeanPool.lean"], base_has_marker=False)


@pytest.mark.parametrize(
    ("stray", "accepted"),
    [
        ([], True),
        (["python/other.py"], False),
        (["LeanPool/A/sub/formalization.yaml"], False),
    ],
)
def test_challenge_migration_accepts_only_project_root_manifests(
    stray: list[str], accepted: bool
) -> None:
    """A migration can update project records within its existing scope."""
    paths = [
        "LeanPool/A/Challenge.lean",
        "LeanPool/A/Submission.lean",
        "LeanPool/projects/a.yaml",
        "LeanPool/A/formalization.yaml",
        "scripts/ci/LeanPoolLinters/Challenge.lean",
        "python/lean_pool/quality.py",
        *stray,
    ]
    assert challenge_migration(paths, base_has_marker=False) is accepted
    assert (not separation_errors(paths, base_has_marker=False)) is accepted
    assert not challenge_migration(paths, base_has_marker=True)


@pytest.mark.parametrize(
    "paths",
    [
        ["LeanPool/A.lean", "python/lean_pool/quality.py"],
        ["LeanPool.lean"],
        ["LeanPool/A.lean", "LeanPool/projects/nested/a.yaml"],
    ],
)
def test_invalid_single_pr_cannot_hide_in_batch(paths: list[str]) -> None:
    """Queue grouping creates no exemption for mixed changes or the shared root."""
    assert separation_errors(paths)


def test_version_bump_exception_is_preserved() -> None:
    """A proof update alongside pinned version metadata keeps its existing policy."""
    assert not separation_errors(["LeanPool/A.lean", "lean-toolchain"])


def test_lossless_layout_migration_retains_separation() -> None:
    """The legacy base permits its existing content paths but no mixed tooling."""
    files = ["LeanPool.lean", "LeanPool/projects.yml", "LeanPool/projects/a.yaml"]
    assert not separation_errors(files, legacy=True)
    assert separation_errors(files + ["python/lean_pool/quality.py"], legacy=True)


def test_project_formalization_is_allowed_with_content_or_tooling() -> None:
    """A metadata backfill and a new project's proof files each keep their scope."""
    metadata = "LeanPool/A/formalization.yaml"
    proof = "LeanPool/A/Main.lean"
    tooling = "python/lean_pool/formalization.py"
    assert not separation_errors([proof, metadata])
    assert not separation_errors([tooling, metadata])
    assert separation_errors([proof, tooling, metadata]) == [tooling]
    assert separation_errors([proof, "LeanPool/A/sub/formalization.yaml"])


@pytest.mark.parametrize(
    ("path", "change", "accepted"),
    [
        ("README.md", FileChange("M", "100644", "old", "new"), False),
        ("LeanPool/projects/a.yaml", FileChange("A", "100644", "0", "new"), False),
        ("LeanPool/A.lean", FileChange("D", "000000", "old", "0"), False),
        ("LeanPool/A.lean", FileChange("R100", "100644", "old", "old"), False),
        ("LeanPool/A.lean", FileChange("R090", "100644", "old", "new"), True),
        ("LeanPool/A.lean", FileChange("M", "100644", "old", "new"), True),
        ("LeanPool/A.lean", FileChange("M", "100755", "old", "old"), False),
        ("LeanPool/A.lean", FileChange("A", "100644", "0", "new"), True),
        ("LeanPool/A.lean", FileChange("A", "120000", "0", "new"), False),
        ("LeanPool/A.lean", FileChange("A", "160000", "0", "new"), False),
    ],
)
def test_contribution_requires_added_or_modified_lean(
    path: str, change: FileChange, accepted: bool
) -> None:
    """Files must include a Lean contribution for PRs by other users."""
    files = {path: change}
    assert queue_guard.contributes_lean(files) is accepted
    queue_guard.check_changes(
        files, author="Vilin97", legacy=False, base_has_marker=True
    )
    if accepted:
        queue_guard.check_changes(
            files, author="another_user", legacy=False, base_has_marker=True
        )
    else:
        with pytest.raises(
            SystemExit, match="must add or modify a Lean file"
        ) as rejection:
            queue_guard.check_changes(
                files, author="another_user", legacy=False, base_has_marker=True
            )
        # Proposals belong in the checklist, not in a new issue.
        assert str(rejection.value).endswith("/issues/1209")


@pytest.mark.parametrize(
    ("change_kind", "expected_status", "accepted"),
    [
        ("mode only", "M", False),
        ("mode and content", "M", True),
        ("rename only", "R", False),
        ("rename and content", "R", True),
        ("symlink", "A", False),
    ],
)
def test_contribution_with_real_git_changes(
    tmp_path: Path, change_kind: str, expected_status: str, accepted: bool
) -> None:
    """Check real blob identities, modes and destination paths."""

    def git(*args: str) -> str:
        return queue_guard.git(tmp_path, *args)

    git("init")
    git("config", "user.email", "test@example.org")
    git("config", "user.name", "Test")
    path = tmp_path / "A file.lean"
    path.write_text("".join(f"-- Common source line {i}\n" for i in range(20)))
    git("add", ".")
    git("commit", "-m", "base")

    if change_kind.startswith("mode"):
        path.chmod(0o755)
        git("config", "core.fileMode", "true")
    if change_kind.startswith("rename"):
        destination = tmp_path / "Renamed file.lean"
        path.rename(destination)
        path = destination
    if change_kind.endswith("content"):
        with path.open("a") as source:
            source.write("-- Added source line\n")
    if change_kind == "symlink":
        target = path
        path = tmp_path / "Alias.lean"
        path.symlink_to(target.name)
    git("add", "-A")
    git("commit", "-m", change_kind)

    files = queue_guard.changed_files(tmp_path, "HEAD^", "HEAD")
    assert list(files) == [path.name]
    assert files[path.name].status.startswith(expected_status)
    assert queue_guard.contributes_lean(files) is accepted


@pytest.fixture
def github_squash(monkeypatch: pytest.MonkeyPatch) -> dict:
    """Provide the API record of a signed one-PR squash commit."""
    squash = {
        "commit": {
            "message": "Maintenance (#42)\n\nDetails",
            "verification": {"verified": True},
        },
        "committer": {"login": "web-flow"},
    }
    responses = {"repos/owner/repo/commits/queue-sha": squash}
    monkeypatch.setattr(queue_guard, "github_json", responses.__getitem__)
    return squash


def test_queue_attribution_requires_a_github_signed_squash(
    github_squash: dict,
) -> None:
    """An unverifiable squash cannot carry an author exemption."""
    github_squash["commit"]["verification"]["verified"] = False
    with pytest.raises(ValueError, match="queue-sha.*Cannot identify a GitHub squash"):
        queue_guard.queue_source("owner/repo", "queue-sha")


@pytest.mark.usefixtures("github_squash")
@pytest.mark.parametrize(
    ("queue_head", "merged", "merge_head", "expected"),
    [
        ("queue-sha", False, None, "Vilin97"),
        (None, True, "queue-sha", "Vilin97"),
        ("superseding-sha", False, None, None),
        (None, False, "queue-sha", None),
        (None, True, "different-sha", None),
        (None, False, None, None),
    ],
)
def test_queue_attribution_requires_exact_github_association(
    monkeypatch: pytest.MonkeyPatch,
    queue_head: str | None,
    merged: bool,
    merge_head: str | None,
    expected: str | None,
) -> None:
    """Require an active entry or final merge for this exact squash SHA."""
    pulls = {
        ("owner/repo", 42): {
            "author": {"login": "Vilin97"},
            "baseRepository": {"nameWithOwner": "Owner/repo"},
            "mergeQueueEntry": {"headCommit": {"oid": queue_head}}
            if queue_head
            else None,
            "merged": merged,
            "mergeCommit": {"oid": merge_head} if merge_head else None,
        },
    }
    monkeypatch.setattr(queue_guard, "queue_pull", lambda *key: pulls[key])
    if expected is None:
        with pytest.raises(ValueError, match="queue-sha.*associate PR #42"):
            queue_guard.queue_source("owner/repo", "queue-sha")
    else:
        source = queue_guard.queue_source("owner/repo", "queue-sha")
        assert source == (42, expected)


@pytest.mark.usefixtures("github_squash")
def test_queue_attribution_requires_available_metadata(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Report the squash SHA when GitHub metadata cannot be fetched."""

    def time_out(*_args: object, **_kwargs: object) -> None:
        raise subprocess.TimeoutExpired("gh api graphql", 60)

    monkeypatch.setattr(subprocess, "check_output", time_out)
    with pytest.raises(ValueError, match="queue-sha.*timed out"):
        queue_guard.queue_source("owner/repo", "queue-sha")


@pytest.mark.usefixtures("github_squash")
@pytest.mark.parametrize(
    ("metadata", "reason"),
    [
        (b'{"errors":[{"message":"unavailable"}]}', "incomplete"),
        (b'{"data":{"repository":{"pullRequest":null}}}', "Cannot read queue PR #42"),
    ],
)
def test_queue_attribution_rejects_incomplete_metadata(
    monkeypatch: pytest.MonkeyPatch, metadata: bytes, reason: str
) -> None:
    """Missing or partially available GraphQL data fails with the squash SHA."""
    monkeypatch.setattr(subprocess, "check_output", lambda *_, **__: metadata)
    with pytest.raises(ValueError, match=f"queue-sha.*{reason}"):
        queue_guard.queue_source("owner/repo", "queue-sha")


def configured_review(
    significance: str, *, head: str = "a" * 40, **fields: object
) -> dict:
    """A configured review comment as the renderer and the worker write it."""
    from lean_pool import review

    outcomes = [
        review.RubricOutcome(
            spec=spec,
            result=review.ReviewResult(
                payload={"verdict": "pass", "bottom_line": "Fine."},
                usage=None,
                tier="flex",
                truncation=None,
                model="model",
                effort="xhigh",
            ),
            verdict=significance if spec.key == "significance" else "pass",
        )
        for spec in review.PROJECT_RUBRICS
    ]
    body = review.render_rubric_comment(
        outcomes,
        verdict=review.aggregate_verdict(outcomes, truncated=False),
        model="model",
        reviewed_head_sha=head,
    )
    return {
        "author_association": "MEMBER",
        "body": f"[job:llm-review]\n\n{body}",
        "updated_at": "2026-12-01T00:00:00Z",
        "user": {"login": "Vilin97", "id": 17322558},
    } | fields


@pytest.mark.parametrize(
    ("comments", "blocked"),
    [
        ([], False),
        ([configured_review("pass")], False),
        ([configured_review("block")], True),
        # A comment that predates job tags starts with the marker itself.
        (
            [
                configured_review("block")
                | {"body": configured_review("block")["body"].split("\n\n", 1)[1]}
            ],
            True,
        ),
        # A new pass on the same head does not clear an existing block.
        (
            [
                configured_review("pass", updated_at="2026-12-02T00:00:00Z"),
                configured_review("block"),
            ],
            True,
        ),
        (
            [
                configured_review("block", updated_at="2026-12-02T00:00:00Z"),
                configured_review("pass"),
            ],
            True,
        ),
        # A contributor cannot clear a block by pasting a passing review.
        (
            [
                configured_review("block"),
                configured_review(
                    "pass",
                    author_association="MEMBER",
                    updated_at="2026-12-02T00:00:00Z",
                    user={"login": "Vilin97", "id": 1},
                ),
            ],
            True,
        ),
        # The check's token may not see an organization membership.
        ([configured_review("block", author_association="CONTRIBUTOR")], True),
        ([configured_review("block", author_association="NONE", user=None)], False),
        # A comment that quotes a review is not one.
        (
            [
                configured_review("block")
                | {"body": "Reply\n\n" + configured_review("block")["body"]}
            ],
            False,
        ),
        # A refactor review does not judge significance.
        (
            [configured_review("block") | {"body": "<!-- lean-pool-llm-review -->\n"}],
            False,
        ),
    ],
)
def test_authenticated_significance_decisions(
    comments: list[dict], blocked: bool
) -> None:
    """A standing significance block is read from what the renderer writes."""
    assert queue_guard.significance_blocked(comments) is blocked


def test_a_block_on_another_rubric_does_not_stop_the_queue() -> None:
    """Only significance is binding; the reviewer settles the other findings."""
    comment = configured_review("pass")
    row = "| Novelty | ✅ `pass` |"
    assert row in comment["body"]
    comment["body"] = comment["body"].replace(row, "| Novelty | 🛑 `block` |")
    assert not queue_guard.significance_blocked([comment])


def test_report_prose_does_not_supply_a_significance_verdict() -> None:
    """Only the row in the renderer's verdict table supplies a legacy decision."""
    comment = configured_review("pass")
    comment["body"] += "\n### Findings\n\n| Significance | 🛑 `block` | quoted |\n"
    assert not queue_guard.significance_blocked([comment])


def test_significance_survives_sticky_edits(monkeypatch: pytest.MonkeyPatch) -> None:
    """A later refactor report on the sticky comment cannot erase a block."""
    from lean_pool import review

    blocked = configured_review("block")
    refactor = review.render_comment(
        {"assessment": {}, "findings": []},
        model="model",
        usage=None,
        tier="flex",
        reviewed_head_sha="b" * 40,
        kind="refactor",
    )
    updated = {
        **blocked,
        "body": "[job:llm-review]\n\n" + refactor,
        "created_at": blocked["updated_at"],
        "updated_at": "2026-12-02T00:00:00Z",
        "node_id": "configured-comment",
    }
    monkeypatch.setattr(
        queue_guard,
        "review_comment_history",
        lambda node_id: (
            [(blocked["updated_at"], blocked["body"])]
            if node_id == "configured-comment"
            else []
        ),
    )
    assert queue_guard.significance_blocked([updated])


@pytest.mark.parametrize(
    ("head", "target", "blocked"),
    [
        ("b" * 40, "a" * 40, False),
        ("a" * 40, "a" * 40, True),
        ("b" * 40, "c" * 40, True),
        ("b" * 40, None, True),
    ],
)
def test_clearing_pass_addresses_the_standing_block(
    head: str, target: str | None, blocked: bool
) -> None:
    """Require a linked pass from a distinct reviewed head to clear a block."""
    earlier = configured_review("block")
    later = configured_review("pass", head=head, updated_at="2026-12-02T00:00:00Z")
    if target is not None:
        marker = "<!-- lean-pool-llm-review -->"
        later["body"] = later["body"].replace(
            marker, f"{marker}\n<!-- lean-pool-significance-clears: {target} -->", 1
        )
    assert queue_guard.significance_blocked([later, earlier]) is blocked


def test_moderation_can_neither_clear_nor_create_a_significance_decision(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Use signed editor history even when the REST body's marker has gone."""
    original = configured_review("block")
    updated = {
        **original,
        "body": "Hidden after moderation.",
        "created_at": original["updated_at"],
        "updated_at": "2026-12-02T00:00:00Z",
        "node_id": "configured-comment",
    }
    monkeypatch.setattr(
        queue_guard,
        "review_comment_history",
        lambda _: [(original["updated_at"], original["body"])],
    )
    assert queue_guard.significance_blocked([updated])

    passing = configured_review("pass", head="b" * 40)["body"]
    marker = "<!-- lean-pool-llm-review -->"
    updated["body"] = passing.replace(
        marker, f"{marker}\n<!-- lean-pool-significance-clears: {'a' * 40} -->", 1
    )
    assert queue_guard.significance_blocked([updated])

    original = configured_review("pass")
    updated["body"] = configured_review("block")["body"]
    assert not queue_guard.significance_blocked([updated])


def test_history_reads_only_the_configured_publishers_revisions(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Inspect every edit page and filter by GitHub account ID."""
    import json
    import subprocess

    def edit(date: str, body: str, editor: int, deleted_at: str | None = None) -> dict:
        return {
            "editedAt": date,
            "diff": body,
            "editor": {"databaseId": editor},
            "deletedAt": deleted_at,
        }

    def page(*nodes: dict) -> dict:
        return {"data": {"node": {"userContentEdits": {"nodes": list(nodes)}}}}

    def output(command: list[str], *, timeout: int) -> bytes:
        assert "--paginate" in command and "--slurp" in command
        assert "id=configured-comment" in command
        assert timeout == 60
        return json.dumps(
            [
                page(edit("2026-12-04", "newest", 17322558)),
                page(edit("2026-12-03", "different editor", 1)),
                page(edit("2026-12-02", "deleted", 17322558, "2026-12-04")),
                page(edit("2026-12-01", "oldest", 17322558)),
            ]
        ).encode()

    monkeypatch.setattr(subprocess, "check_output", output)
    assert queue_guard.review_comment_history("configured-comment") == [
        ("2026-12-01", "oldest"),
        ("2026-12-04", "newest"),
    ]


def test_every_page_of_comments_is_read(monkeypatch: pytest.MonkeyPatch) -> None:
    """A review posted after a hundred other comments still counts."""
    chatter = [configured_review("pass", body="Thanks.")] * 100
    pages = {1: chatter, 2: [configured_review("block")]}
    monkeypatch.setattr(
        queue_guard,
        "github_json",
        lambda endpoint: pages[int(endpoint.rpartition("page=")[2])],
    )
    assert len(queue_guard.issue_comments("owner/repo", 42)) == 101
    with pytest.raises(SystemExit, match="PR #42 blocks it on significance"):
        queue_guard.check_significance("owner/repo", 42)


def test_merge_queue_checks_significance_of_every_lean_pr(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A batch fails when any of its PRs has a standing significance block."""

    def git(*args: str) -> str:
        return queue_guard.git(tmp_path, *args).strip()

    git("init")
    git("config", "user.email", "test@example.org")
    git("config", "user.name", "Test")
    git("commit", "--allow-empty", "-m", "base")
    base = git("rev-parse", "HEAD")
    numbers = {}
    (tmp_path / "LeanPool").mkdir()
    for number in (1, 2):
        (tmp_path / f"LeanPool/P{number}.lean").write_text("module\n")
        git("add", ".")
        git("commit", "-m", f"Project (#{number})")
        numbers[git("rev-parse", "HEAD")] = number

    verdicts = {1: "pass", 2: "pass"}
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("GITHUB_REPOSITORY", "owner/repo")
    monkeypatch.setattr(
        "sys.argv", ["queue_guard", "--base", base, "--head", git("rev-parse", "HEAD")]
    )
    monkeypatch.setattr(
        queue_guard, "queue_source", lambda _, commit: (numbers[commit], "someone")
    )
    monkeypatch.setattr(
        queue_guard,
        "issue_comments",
        lambda _, number: [configured_review(verdicts[number])],
    )
    queue_guard.main()
    verdicts[2] = "block"
    with pytest.raises(SystemExit, match="PR #2 blocks it on significance"):
        queue_guard.main()
