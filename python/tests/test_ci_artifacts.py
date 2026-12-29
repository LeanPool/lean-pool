"""Validate exact-tree build reuse and safe fallback for unavailable artifacts."""

from __future__ import annotations

import io
import json
import os
import stat
import subprocess
import sys
import tarfile
import zipfile
from collections.abc import Iterator
from pathlib import Path

import pytest

from lean_pool import ci_artifacts


def test_project_build_files_never_walks_other_projects(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Walking the whole pool's build to keep one project took over a minute."""
    kept = {
        ".lake/build/ir/LeanPool/B.setup.json",
        ".lake/build/ir/LeanPool/B/Deep/File.c",
        ".lake/build/lib/lean/LeanPool/B.olean",
        ".lake/build/lib/lean/LeanPool/B/File.olean",
    }
    others = {
        ".lake/build/ir/LeanPool/A/File.c",
        ".lake/build/lib/lean/LeanPool/BB.olean",
        ".lake/build/lib/lean/LeanPool/BB/File.olean",
    }
    for name in kept | others:
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(name)
    walked = []
    walk = Path.rglob

    def record(self: Path, pattern: str) -> Iterator[Path]:
        walked.append(self.relative_to(tmp_path / ".lake/build").as_posix())
        return walk(self, pattern)

    monkeypatch.setattr(Path, "rglob", record)
    files = ci_artifacts.project_build_files(tmp_path, ["B"])
    assert {path.relative_to(tmp_path).as_posix() for path in files} == kept
    assert walked == ["ir/LeanPool/B", "lib/lean/LeanPool/B"]


def test_wait_command_only_waits_for_exact_head_build(monkeypatch) -> None:
    """The prerequisite polls the producer without installing or compiling output."""
    calls = []
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "ci_artifacts",
            "wait",
            "--repository",
            "owner/repo",
            "--head",
            "abc123",
            "--event",
            "pull_request",
            "--wait-seconds",
            "18000",
        ],
    )

    def matching(repository, head, event):
        calls.append((repository, head, event))
        return {"id": 7}

    def waiting(repository, run, seconds):
        calls.append((repository, run, seconds))
        return 9

    def unexpected(*args, **kwargs):
        pytest.fail("Build waiting must not restore or compile output")

    monkeypatch.setattr(ci_artifacts, "matching_run", matching)
    monkeypatch.setattr(ci_artifacts, "wait_for_artifact", waiting)
    monkeypatch.setattr(ci_artifacts, "reuse_build", unexpected)
    monkeypatch.setattr(ci_artifacts, "download_build", unexpected)
    ci_artifacts.main()
    assert calls[0] == ("owner/repo", "abc123", "pull_request")
    assert calls[1][:2] == ("owner/repo", {"id": 7})
    assert 17999 <= calls[1][2] <= 18000


def test_build_wait_handles_late_producer_with_one_deadline(monkeypatch) -> None:
    """Starting before Lean CI appears must not trigger another cold pool build."""
    clock = [0]
    runs = iter([None, {"id": 7}])
    monkeypatch.setattr(ci_artifacts.time, "monotonic", lambda: clock[0])
    monkeypatch.setattr(
        ci_artifacts.time,
        "sleep",
        lambda seconds: clock.__setitem__(0, clock[0] + seconds),
    )
    monkeypatch.setattr(ci_artifacts, "matching_run", lambda *args: next(runs))
    calls = []

    def waiting(repository, run, seconds):
        calls.append((repository, run, seconds))
        return 9

    monkeypatch.setattr(ci_artifacts, "wait_for_artifact", waiting)
    assert ci_artifacts.wait_for_build("owner/repo", "abc123", "pull_request", 100) == 9
    assert calls == [("owner/repo", {"id": 7}, 80)]


def test_build_wait_stops_when_producer_never_appears(monkeypatch) -> None:
    """Unavailable output retains bounded waiting and the regular build fallback."""
    monkeypatch.setattr(ci_artifacts, "matching_run", lambda *args: None)
    assert (
        ci_artifacts.wait_for_build("owner/repo", "abc123", "pull_request", 0) is None
    )


def run_states(monkeypatch, states: list[str]) -> list[float]:
    """Answer run reads with ``states`` in turn and return the sleeps taken."""
    clock, sleeps = [0.0], []
    remaining = iter(states)

    def sleep(seconds: float) -> None:
        sleeps.append(seconds)
        clock[0] += seconds

    monkeypatch.setattr(ci_artifacts.time, "monotonic", lambda: clock[0])
    monkeypatch.setattr(ci_artifacts.time, "sleep", sleep)
    monkeypatch.setattr(
        ci_artifacts,
        "matching_run",
        lambda *args: {"id": 7, "html_url": "https://example.invalid/7"},
    )

    def response(endpoint: str) -> dict:
        assert endpoint == "repos/owner/repo/actions/runs/7"
        return {"status": next(remaining), "conclusion": "success"}

    monkeypatch.setattr(ci_artifacts, "github_json", response)
    return sleeps


def test_run_wait_ends_when_the_run_does(monkeypatch) -> None:
    """Main saves its pool build last, so the consumer waits for the run's end."""
    sleeps = run_states(monkeypatch, ["in_progress", "in_progress", "completed"])
    assert ci_artifacts.wait_for_run("owner/repo", "abc123", "push", 7200)
    assert sleeps == [20, 20]


def test_run_wait_is_bounded(monkeypatch) -> None:
    """A run that outlasts the window must not hold the consumer for ever."""
    sleeps = run_states(monkeypatch, ["in_progress"] * 10)
    assert not ci_artifacts.wait_for_run("owner/repo", "abc123", "push", 50)
    assert sleeps == [20, 20, 10]


def test_run_wait_returns_at_once_without_a_run(monkeypatch) -> None:
    """A pull request's head has no push run; nothing may be waited for."""
    monkeypatch.setattr(ci_artifacts, "matching_run", lambda *args: None)
    monkeypatch.setattr(
        ci_artifacts.time, "sleep", lambda seconds: pytest.fail("waited for no run")
    )
    assert not ci_artifacts.wait_for_run("owner/repo", "abc123", "push", 7200)


def test_run_wait_survives_an_unavailable_api(monkeypatch) -> None:
    """A failed read falls back to restoring what exists, as a failed reuse does."""

    def unavailable(*args):
        raise subprocess.CalledProcessError(1, ["gh", "api"])

    monkeypatch.setattr(ci_artifacts, "matching_run", unavailable)
    assert not ci_artifacts.wait_for_run("owner/repo", "abc123", "push", 7200)


def test_wait_run_command_neither_restores_nor_fails(monkeypatch) -> None:
    """The step before the cache restore only waits; its exit status is success."""
    calls = []
    monkeypatch.setattr(
        sys,
        "argv",
        ["ci_artifacts", "wait-run", "--repository", "owner/repo"]
        + ["--head", "abc123", "--event", "push"],
    )
    monkeypatch.setattr(
        ci_artifacts, "wait_for_run", lambda *args: calls.append(args) or False
    )
    for name in ("reuse_build", "download_build", "wait_for_build"):
        monkeypatch.setattr(
            ci_artifacts, name, lambda *args, **kwargs: pytest.fail("must only wait")
        )
    ci_artifacts.main()
    assert calls == [("owner/repo", "abc123", "push", 7200)]


@pytest.fixture
def repository(tmp_path: Path) -> Path:
    """Create a committed source tree with an ignored synthetic Lake build."""
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        (tmp_path / name).write_text(name)
    (tmp_path / ".gitignore").write_text(".lake/\n*.tar.gz\n")
    (tmp_path / ".lake/build/lib/lean").mkdir(parents=True)
    (tmp_path / ".lake/build/lib/lean/LeanPool.olean").write_bytes(b"compiled")
    for command in (
        ["init", "-q"],
        ["add", "."],
        [
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-qm",
            "initial",
        ],
    ):
        subprocess.run(["git", *command], cwd=tmp_path, check=True)
    return tmp_path


def test_build_round_trip(repository: Path) -> None:
    """Matching output replaces the old build completely, including removed modules."""
    archive = repository / "build.tar.gz"
    ci_artifacts.pack_build(repository, archive)
    output = repository / ".lake/build/lib/lean/LeanPool.olean"
    output.write_bytes(b"old")
    stale = output.with_name("Removed.olean")
    stale.touch()
    assert ci_artifacts.restore_build(repository, archive)
    assert output.read_bytes() == b"compiled"
    assert not stale.exists()


def test_mismatched_configuration_preserves_current_build(repository: Path) -> None:
    """An incompatible toolchain never replaces the fallback build."""
    archive = repository / "build.tar.gz"
    ci_artifacts.pack_build(repository, archive)
    (repository / "lean-toolchain").write_text("other version")
    assert not ci_artifacts.restore_build(repository, archive)
    assert (
        repository / ".lake/build/lib/lean/LeanPool.olean"
    ).read_bytes() == b"compiled"


def test_mismatched_tree_preserves_current_build(repository: Path) -> None:
    """A different source tree cannot reuse a same-toolchain artifact."""
    archive = repository / "build.tar.gz"
    ci_artifacts.pack_build(repository, archive)
    (repository / "Added.lean").write_text("-- new source\n")
    subprocess.run(["git", "add", "Added.lean"], cwd=repository, check=True)
    subprocess.run(
        [
            "git",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-qm",
            "change",
        ],
        cwd=repository,
        check=True,
    )
    assert not ci_artifacts.restore_build(repository, archive)


def test_pack_rejects_dirty_checkout(repository: Path) -> None:
    """The producer cannot label modified build inputs with the committed tree."""
    (repository / "lakefile.toml").write_text("changed options")
    with pytest.raises(subprocess.CalledProcessError):
        ci_artifacts.pack_build(repository, repository / "build.tar.gz")


@pytest.mark.parametrize(
    ("name", "kind"),
    [
        ("../escape", tarfile.REGTYPE),
        ("/tmp/escape", tarfile.REGTYPE),
        (".lake/build/../../escape", tarfile.REGTYPE),
        ("LeanPool.lean", tarfile.REGTYPE),
        (".lake/build/link", tarfile.SYMTYPE),
        (".lake/build/link", tarfile.LNKTYPE),
    ],
)
def test_unexpected_archive_member_rejected(repository: Path, name: str, kind) -> None:
    """No archive path, symlink, or hardlink can escape the build directory."""
    destination = repository / "build.tar.gz"
    with tarfile.open(destination, "w:gz") as archive:
        payload = json.dumps(ci_artifacts.build_identity(repository)).encode()
        manifest = tarfile.TarInfo(ci_artifacts.MANIFEST_NAME)
        manifest.size = len(payload)
        archive.addfile(manifest, io.BytesIO(payload))
        member = tarfile.TarInfo(name)
        member.type = kind
        member.linkname = "../../../escape"
        archive.addfile(member)
    with pytest.raises(ValueError, match="Unexpected build archive member"):
        ci_artifacts.restore_build(repository, destination)
    assert (repository / ".lake/build/lib/lean/LeanPool.olean").exists()


def test_missing_run_falls_back(repository: Path, monkeypatch) -> None:
    """Docs-only changes and disabled CI retain the regular Lake build path."""
    monkeypatch.setattr(ci_artifacts, "matching_run", lambda *args: None)
    assert not ci_artifacts.reuse_build(repository, "owner/repo", "head", "push", 0)


def test_pull_request_does_not_wait_for_unpublished_build(
    repository: Path, monkeypatch
):
    """PR producers omit full build artifacts, so consumers use Lake immediately."""

    def unexpected_query(*args):
        pytest.fail("PR build reuse must not query or wait for an unpublished artifact")

    monkeypatch.setattr(ci_artifacts, "github_json", unexpected_query)
    output = repository / ".lake/build/lib/lean/LeanPool.olean"
    before = output.read_bytes()
    assert not ci_artifacts.reuse_build(
        repository, "owner/repo", "head", "pull_request", 7200
    )
    assert output.read_bytes() == before


def test_api_error_falls_back(repository: Path, monkeypatch) -> None:
    """Artifact API errors are an optimization miss rather than a docs failure."""

    def unavailable(*args):
        raise subprocess.CalledProcessError(1, "gh")

    monkeypatch.setattr(ci_artifacts, "matching_run", unavailable)
    assert not ci_artifacts.reuse_build(repository, "owner/repo", "head", "push", 0)


def test_matching_run_queries_exact_head_and_event(monkeypatch) -> None:
    """Concurrent PR/push runs cannot accidentally select another workflow's outputs."""
    endpoints = []

    def response(endpoint):
        endpoints.append(endpoint)
        return {"workflow_runs": [{"id": 1}, {"id": 5}]}

    monkeypatch.setattr(ci_artifacts, "github_json", response)
    assert ci_artifacts.matching_run("owner/repo", "abc123", "pull_request") == {
        "id": 5
    }
    assert "lean_action_ci.yml/runs?head_sha=abc123&event=pull_request&" in endpoints[0]


@pytest.mark.parametrize("status", ["completed", "in_progress"])
def test_wait_ends_on_completed_run_or_deadline(monkeypatch, status: str) -> None:
    """Missing artifacts cannot cause an unbounded wait."""

    def response(endpoint):
        return {"artifacts": []} if "/artifacts?" in endpoint else {"status": status}

    monkeypatch.setattr(ci_artifacts, "github_json", response)
    assert ci_artifacts.wait_for_artifact("owner/repo", {"id": 1}, 0) is None


def test_artifact_available_before_quality_finishes(monkeypatch) -> None:
    """Compilation output can be consumed while later checks are still running."""

    def response(endpoint):
        assert "/artifacts?" in endpoint
        return {"artifacts": [{"id": 8, "name": "lean-pool-build", "expired": False}]}

    monkeypatch.setattr(ci_artifacts, "github_json", response)
    assert ci_artifacts.wait_for_artifact("owner/repo", {"id": 1}, 0) == 8


@pytest.mark.parametrize("extension", ["gz", "zst"])
def test_streamed_build_replaces_directory_without_copying(
    repository: Path, monkeypatch, extension: str
) -> None:
    """Both compression formats restore all files without a second directory copy."""
    archive = repository / f"build.tar.{extension}"
    output = repository / ".lake/build/lib/lean/LeanPool.olean"
    ci_artifacts.pack_build(repository, archive)
    output.write_bytes(b"old")
    monkeypatch.setattr(
        ci_artifacts.shutil,
        "copytree",
        lambda *args, **kwargs: pytest.fail("unexpected second build copy"),
    )
    assert ci_artifacts.restore_build(repository, archive)
    assert output.read_bytes() == b"compiled"


@pytest.mark.parametrize("extension", ["gz", "zst"])
def test_truncated_compression_preserves_current_build(
    repository: Path, extension: str
) -> None:
    """Reject incomplete compressed files before installing the staged build."""
    archive = repository / f"build.tar.{extension}"
    ci_artifacts.pack_build(repository, archive)
    archive.write_bytes(archive.read_bytes()[:-8])
    output = repository / ".lake/build/lib/lean/LeanPool.olean"
    output.write_bytes(b"original build")
    with pytest.raises((subprocess.SubprocessError, tarfile.TarError, EOFError)):
        ci_artifacts.restore_build(repository, archive)
    assert output.read_bytes() == b"original build"
    assert not list((repository / ".lake").glob("lean-ci-build-*"))


def test_invalid_member_after_valid_output_preserves_current_build(repository: Path):
    """A later invalid path cannot install an otherwise valid partial build."""
    destination = repository / "build.tar.gz"
    with tarfile.open(destination, "w:gz") as archive:
        for name, payload in (
            (
                ci_artifacts.MANIFEST_NAME,
                json.dumps(ci_artifacts.build_identity(repository)).encode(),
            ),
            (".lake/build/lib/lean/LeanPool.olean", b"replacement"),
            ("../escape", b"invalid"),
        ):
            member = tarfile.TarInfo(name)
            member.size = len(payload)
            archive.addfile(member, io.BytesIO(payload))
    with pytest.raises(ValueError, match="Unexpected build archive member"):
        ci_artifacts.restore_build(repository, destination)
    assert (
        repository / ".lake/build/lib/lean/LeanPool.olean"
    ).read_bytes() == b"compiled"


def test_unchanged_files_share_disk_until_install(repository: Path, monkeypatch):
    """Staging consumes space for changed files while preserving original metadata."""
    archive = repository / "build.tar.gz"
    output = repository / ".lake/build/lib/lean/LeanPool.olean"
    output.chmod(0o755)
    ci_artifacts.pack_build(repository, archive)
    archived_time = output.stat().st_mtime_ns
    output.chmod(0o600)
    os.utime(output, ns=(1_000_000_000, 1_000_000_000))
    original = ci_artifacts._extract_build

    def extract(root, contents, temporary, reused):
        result = original(root, contents, temporary, reused)
        staged = temporary / output.relative_to(repository)
        assert staged.samefile(output)
        assert output.stat().st_mtime_ns == 1_000_000_000
        assert stat.S_IMODE(output.stat().st_mode) == 0o600
        assert output.stat().st_nlink == 2
        return result

    monkeypatch.setattr(ci_artifacts, "_extract_build", extract)
    assert ci_artifacts.restore_build(repository, archive)
    assert abs(output.stat().st_mtime_ns - archived_time) <= 1_000
    assert stat.S_IMODE(output.stat().st_mode) == 0o755
    assert output.stat().st_nlink == 1


def test_duplicate_member_cannot_overwrite_shared_cache(repository: Path):
    """Reject duplicate paths before extraction could write through a hard link."""
    destination = repository / "build.tar.gz"
    output = repository / ".lake/build/lib/lean/LeanPool.olean"
    metadata = output.stat()
    with tarfile.open(destination, "w:gz") as archive:
        for name, payload in (
            (
                ci_artifacts.MANIFEST_NAME,
                json.dumps(ci_artifacts.build_identity(repository)).encode(),
            ),
            (".lake/build/lib/lean/LeanPool.olean", b"compiled"),
            (".lake/build/lib/lean/./LeanPool.olean", b"changed"),
        ):
            member = tarfile.TarInfo(name)
            member.size = len(payload)
            archive.addfile(member, io.BytesIO(payload))
    with pytest.raises(ValueError, match="Unexpected build archive member"):
        ci_artifacts.restore_build(repository, destination)
    assert output.read_bytes() == b"compiled"
    assert output.stat().st_mtime_ns == metadata.st_mtime_ns
    assert output.stat().st_nlink == 1


@pytest.mark.parametrize(
    "name", [ci_artifacts.ARCHIVE_NAME, ci_artifacts.LEGACY_ARCHIVE_NAME]
)
def test_download_accepts_current_and_previous_compression(
    repository: Path, monkeypatch, name: str
) -> None:
    """Documentation can consume builds produced on either side of the rollout."""
    archive = repository / name
    ci_artifacts.pack_build(repository, archive)
    zipped = io.BytesIO()
    with zipfile.ZipFile(zipped, "w") as bundle:
        bundle.write(archive, arcname=name)
    output = repository / ".lake/build/lib/lean/LeanPool.olean"
    output.write_bytes(b"old")

    original_run = subprocess.run

    def download(command, *, stdout, **kwargs):
        if command[0] != "gh":
            return original_run(command, stdout=stdout, **kwargs)
        assert command == ["gh", "api", "repos/owner/repo/actions/artifacts/7/zip"]
        stdout.write(zipped.getvalue())

    monkeypatch.setattr(subprocess, "run", download)
    original_restore = ci_artifacts._restore_archive

    def restore(root, payload):
        downloads = list((root / ".lake").glob("lean-ci-download-*"))
        assert len(downloads) == 1
        assert [path.name for path in downloads[0].iterdir()] == ["artifact.zip"]
        return original_restore(root, payload)

    monkeypatch.setattr(ci_artifacts, "_restore_archive", restore)
    assert ci_artifacts.download_build(repository, "owner/repo", 7)
    assert output.read_bytes() == b"compiled"
    assert not list((repository / ".lake").glob("lean-ci-download-*"))


@pytest.mark.parametrize(
    "name", [ci_artifacts.ARCHIVE_NAME, ci_artifacts.LEGACY_ARCHIVE_NAME]
)
def test_download_rejects_truncated_payload(repository: Path, monkeypatch, name):
    """Decompression must finish before streamed download replaces cached output."""
    archive = repository / name
    ci_artifacts.pack_build(repository, archive)
    zipped = io.BytesIO()
    with zipfile.ZipFile(zipped, "w") as bundle:
        bundle.writestr(name, archive.read_bytes()[:-8])
    output = repository / ".lake/build/lib/lean/LeanPool.olean"
    output.write_bytes(b"old")
    original_run = subprocess.run

    def download(command, *, stdout, **kwargs):
        if command[0] != "gh":
            return original_run(command, stdout=stdout, **kwargs)
        stdout.write(zipped.getvalue())

    monkeypatch.setattr(subprocess, "run", download)
    with pytest.raises((subprocess.SubprocessError, tarfile.TarError, EOFError)):
        ci_artifacts.download_build(repository, "owner/repo", 7)
    assert output.read_bytes() == b"old"
    assert not list((repository / ".lake").glob("lean-ci-*"))


def test_opted_in_minimal_verifier_reuses_exact_pr_build(repository, monkeypatch):
    """The rare full-pool PR consumer can reuse its matching producer output."""
    archive = repository / "build.tar.gz"
    ci_artifacts.pack_build(repository, archive)
    output = repository / ".lake/build/lib/lean/LeanPool.olean"
    output.unlink()
    calls = []

    def matching(repository_name, head, event):
        calls.append((repository_name, head, event))
        return {"id": 7, "html_url": "https://github.com/owner/repo/actions/runs/7"}

    monkeypatch.setattr(ci_artifacts, "matching_run", matching)
    monkeypatch.setattr(ci_artifacts, "wait_for_artifact", lambda *args: 9)
    monkeypatch.setattr(
        ci_artifacts,
        "download_build",
        lambda root, repository_name, artifact: ci_artifacts.restore_build(
            root, archive
        ),
    )
    assert ci_artifacts.reuse_build(
        repository,
        "owner/repo",
        "head",
        "pull_request",
        0,
        pull_request_artifact=True,
    )
    assert calls == [("owner/repo", "head", "pull_request")]
    assert output.exists()


@pytest.mark.parametrize("content_change", [False, True])
def test_project_archive_preserves_shared_main_build(repository, content_change):
    """Infrastructure emits a manifest only; content overlays its own project."""
    base = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=repository, text=True
    ).strip()
    sources = repository / "LeanPool"
    sources.mkdir()
    (repository / "README.md").write_text("infrastructure change")
    if content_change:
        (sources / "New.lean").write_text("def value := 1")
    subprocess.run(["git", "add", "."], cwd=repository, check=True)
    subprocess.run(
        [
            "git",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-qm",
            "PR change",
        ],
        cwd=repository,
        check=True,
    )
    head = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=repository, text=True
    ).strip()
    build = repository / ".lake/build/lib/lean/LeanPool"
    build.mkdir()
    shared = build / "Existing.olean"
    shared.write_bytes(b"main build")
    changed = build / "New.olean"
    changed.write_bytes(b"PR build")
    archive = repository / "projects.tar.gz"
    ci_artifacts.pack_build(repository, archive, base=base, head=head)
    with tarfile.open(archive) as contents:
        names = contents.getnames()
        assert shared.relative_to(repository).as_posix() not in names
        assert (changed.relative_to(repository).as_posix() in names) == content_change
        assert len(names) == (2 if content_change else 1)
    shared.write_bytes(b"newer shared main build")
    changed.unlink()
    assert ci_artifacts.restore_build(repository, archive)
    assert shared.read_bytes() == b"newer shared main build"

    assert changed.exists() == content_change
    # Exact checkout identity still guards even empty project archives.
    (repository / "README.md").write_text("later change")
    subprocess.run(["git", "add", "."], cwd=repository, check=True)
    subprocess.run(
        [
            "git",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-qm",
            "later",
        ],
        cwd=repository,
        check=True,
    )
    assert not ci_artifacts.restore_build(repository, archive)
    assert shared.read_bytes() == b"newer shared main build"


def test_project_overlay_rejects_unowned_outputs_before_install(repository):
    """A bad overlay cannot replace an unrelated main-cache module."""
    destination = repository / "malformed.tar.gz"
    identity = ci_artifacts.build_identity(repository) | {"projects": ["New"]}
    with tarfile.open(destination, "w:gz") as archive:
        payload = json.dumps(identity).encode()
        entry = tarfile.TarInfo(ci_artifacts.MANIFEST_NAME)
        entry.size = len(payload)
        archive.addfile(entry, io.BytesIO(payload))
        for name in ("New", "Existing"):
            entry = tarfile.TarInfo(f".lake/build/lib/lean/LeanPool/{name}.olean")
            entry.size = 3
            archive.addfile(entry, io.BytesIO(b"bad"))
    with pytest.raises(ValueError, match="Unexpected build archive member"):
        ci_artifacts.restore_build(repository, destination)
    assert not (repository / ".lake/build/lib/lean/LeanPool/New.olean").exists()
    assert (
        repository / ".lake/build/lib/lean/LeanPool.olean"
    ).read_bytes() == b"compiled"


def _queue_responses(conclusion: str, artifacts: list[dict]):
    def response(endpoint):
        if "/artifacts?" in endpoint:
            assert endpoint.startswith("repos/owner/repo/actions/runs/9/artifacts?")
            return {"artifacts": artifacts}
        assert "head_sha=abc123&event=merge_group&" in endpoint
        return {
            "workflow_runs": [
                {"id": 3, "conclusion": "success"},
                {"id": 9, "conclusion": conclusion},
            ]
        }

    return response


def test_queue_build_uses_latest_green_exact_head_run(monkeypatch) -> None:
    """Main restores only an unexpired full build from the merged queue attempt."""
    artifacts = [
        {"id": 4, "name": "lean-pool-build", "expired": False},
        {"id": 6, "name": "lean-pool-build", "expired": True},
        {"id": 8, "name": "rebase-project-build", "expired": False},
    ]
    monkeypatch.setattr(
        ci_artifacts, "github_json", _queue_responses("success", artifacts)
    )
    assert ci_artifacts.queue_build_artifact("owner/repo", "abc123") == 4


def test_queue_build_ignores_failed_latest_attempt(monkeypatch) -> None:
    """A newer failed attempt is never hidden by an older green one."""
    artifacts = [{"id": 4, "name": "lean-pool-build", "expired": False}]
    monkeypatch.setattr(
        ci_artifacts, "github_json", _queue_responses("failure", artifacts)
    )
    assert ci_artifacts.queue_build_artifact("owner/repo", "abc123") is None


def test_queue_build_check_does_not_download(repository: Path, monkeypatch) -> None:
    """The planner only asks whether the archive exists; the build job installs it."""
    monkeypatch.setattr(ci_artifacts, "queue_build_artifact", lambda *args: 4)

    def unexpected(*args):
        pytest.fail("checking must not download the build")

    monkeypatch.setattr(ci_artifacts, "download_build", unexpected)
    assert ci_artifacts.reuse_queue_build(
        repository, "owner/repo", "abc123", check_only=True
    )


def test_queue_build_restore_installs_artifact(repository: Path, monkeypatch) -> None:
    """The build job installs the queue's archive through the verified download."""
    downloads = []
    monkeypatch.setattr(ci_artifacts, "queue_build_artifact", lambda *args: 4)
    monkeypatch.setattr(
        ci_artifacts,
        "download_build",
        lambda root, repository, artifact: downloads.append(artifact) or True,
    )
    assert ci_artifacts.reuse_queue_build(repository, "owner/repo", "abc123")
    assert downloads == [4]


@pytest.mark.parametrize("failure", [None, subprocess.CalledProcessError(1, "gh")])
def test_queue_build_miss_falls_back(repository: Path, monkeypatch, failure) -> None:
    """A missing archive or API error leaves the ordinary build path in place."""

    def lookup(*args):
        if failure is not None:
            raise failure

    monkeypatch.setattr(ci_artifacts, "queue_build_artifact", lookup)
    assert not ci_artifacts.reuse_queue_build(
        repository, "owner/repo", "abc123", check_only=True
    )


@pytest.mark.parametrize("restored", [True, False])
def test_restore_queue_command_reports_outcome(monkeypatch, restored: bool) -> None:
    """The planner and build job branch on the command's exit status."""
    calls = []

    def reuse(root, repository, head, *, check_only):
        calls.append((repository, head, check_only))
        return restored

    monkeypatch.setattr(ci_artifacts, "reuse_queue_build", reuse)
    monkeypatch.setattr(
        sys,
        "argv",
        ["ci_artifacts", "restore-queue", "--repository", "o/r", "--head", "h"],
    )
    with pytest.raises(SystemExit) as exit_info:
        ci_artifacts.main()
    assert exit_info.value.code == (0 if restored else 1)
    assert calls == [("o/r", "h", False)]
