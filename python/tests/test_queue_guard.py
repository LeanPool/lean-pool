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
        queue_guard.queue_author("owner/repo", "queue-sha")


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
            queue_guard.queue_author("owner/repo", "queue-sha")
    else:
        assert queue_guard.queue_author("owner/repo", "queue-sha") == expected


@pytest.mark.usefixtures("github_squash")
def test_queue_attribution_requires_available_metadata(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Report the squash SHA when GitHub metadata cannot be fetched."""

    def time_out(*_args: object, **_kwargs: object) -> None:
        raise subprocess.TimeoutExpired("gh api graphql", 60)

    monkeypatch.setattr(subprocess, "check_output", time_out)
    with pytest.raises(ValueError, match="queue-sha.*timed out"):
        queue_guard.queue_author("owner/repo", "queue-sha")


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
        queue_guard.queue_author("owner/repo", "queue-sha")
