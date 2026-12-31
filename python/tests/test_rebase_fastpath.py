"""The rebase shortcut must reject edits that need a fresh full validation."""

from __future__ import annotations

import json
import shutil
import subprocess
import tarfile
from collections.abc import Iterator
from pathlib import Path

import pytest

from lean_pool import rebase_fastpath


def _git(root: Path, *arguments: str) -> str:
    return subprocess.check_output(["git", *arguments], cwd=root, text=True).strip()


def _run(root: Path, *arguments: str) -> None:
    subprocess.run(["git", *arguments], cwd=root, check=True, capture_output=True)


def _index(root: Path) -> None:
    modules = sorted(path.stem for path in (root / "LeanPool").glob("*.lean"))
    (root / "LeanPool.lean").write_text(
        "module  -- shake: keep-all --deprecated_module: ignore\n\n"
        + "".join(f"public import LeanPool.{name}\n" for name in modules)
    )


def _commit(root: Path, message: str) -> str:
    _run(root, "add", ".")
    _run(root, "commit", "-qm", message)
    return _git(root, "rev-parse", "HEAD")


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
    files = rebase_fastpath.project_build_files(tmp_path, {"B"})
    assert {path.relative_to(tmp_path).as_posix() for path in files} == kept
    assert walked == ["ir/LeanPool/B", "lib/lean/LeanPool/B"]


@pytest.fixture
def rebased(tmp_path: Path) -> tuple[Path, str, str, str, str]:
    """Construct a passing PR followed by a mechanical content merge of main."""
    root = tmp_path / "repo"
    root.mkdir()
    _run(root, "init", "-q", "-b", "main")
    _run(root, "config", "user.email", "test@example.com")
    _run(root, "config", "user.name", "Test")
    (root / "LeanPool").mkdir()
    (root / "LeanPool/A.lean").write_text("module\n")
    (root / "LeanPool/projects.yml").write_text("projects:\n  - slug: a\n")
    for name in rebase_fastpath.PINNED_INPUTS:
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text('name = "test"\n' if name == "lakefile.toml" else name)
    _index(root)
    old_base = _commit(root, "base")

    _run(root, "checkout", "-qb", "pr")
    (root / "LeanPool/B.lean").write_text("module\npublic import LeanPool.A\n")
    (root / "LeanPool/projects.yml").write_text("projects:\n  - slug: a\n  - slug: b\n")
    _index(root)
    previous = _commit(root, "add B")

    _run(root, "checkout", "-q", "main")
    (root / "LeanPool/C.lean").write_text("module\npublic import LeanPool.A\n")
    (root / "LeanPool/projects.yml").write_text("projects:\n  - slug: a\n  - slug: c\n")
    _index(root)
    base = _commit(root, "add C")

    _run(root, "checkout", "-q", "pr")
    subprocess.run(
        ["git", "merge", "--no-ff", "--no-commit", "main"],
        cwd=root,
        capture_output=True,
    )
    (root / "LeanPool/projects.yml").write_text(
        "projects:\n  - slug: a\n  - slug: c\n  - slug: b\n"
    )
    _index(root)
    head = _commit(root, "merge main")
    return root, old_base, previous, base, head


def _github(
    monkeypatch: pytest.MonkeyPatch, previous: str, *, green: bool = True
) -> None:
    def read(endpoint: str) -> dict:
        if endpoint.endswith("/artifacts?per_page=100"):
            return {
                "artifacts": [
                    {"id": 8, "name": rebase_fastpath.ARTIFACT, "expired": False}
                ]
            }
        return {
            "workflow_runs": [
                {
                    "id": 7,
                    "head_sha": previous,
                    "conclusion": "success" if green else "failure",
                    # GitHub may report the PR's current base on an old run.
                    "pull_requests": [{"number": 42, "base": {"sha": "f" * 40}}],
                }
            ]
        }

    monkeypatch.setattr(rebase_fastpath, "github_json", read)


def test_green_content_rebase_uses_fast_path(
    rebased: tuple[Path, str, str, str, str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """A green PR and unchanged owned module can reuse its compiled project."""
    root, _, previous, base, head = rebased
    _github(monkeypatch, previous)
    result = rebase_fastpath.decision(
        root, "owner/repo", "lean_action_ci.yml", 42, head, base
    )
    assert result == {
        "eligible": True,
        "reason": "verified rebase",
        "run_id": 7,
        "previous_head": previous,
    }
    assert rebase_fastpath.check_index(root)
    (root / "LeanPool.lean").write_text("module\n")
    assert not rebase_fastpath.check_index(root)


def test_missing_green_run_or_artifact_falls_back(
    rebased: tuple[Path, str, str, str, str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """Unverified or expired evidence never bypasses Lean compilation."""
    root, _, previous, base, head = rebased
    _github(monkeypatch, previous, green=False)
    assert not rebase_fastpath.decision(
        root, "owner/repo", "lean_action_ci.yml", 42, head, base
    )["eligible"]
    _github(monkeypatch, previous)
    monkeypatch.setattr(rebase_fastpath, "_has_build_artifact", lambda *_: False)
    assert not rebase_fastpath.decision(
        root, "owner/repo", "lean_action_ci.yml", 42, head, base
    )["eligible"]
    assert rebase_fastpath.decision(root, "owner/repo", "docs.yml", 42, head, base)[
        "eligible"
    ]


def test_merged_pr_run_can_have_no_pull_request_association(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """GitHub removes PR associations from old runs after their PR merges."""
    head = "a" * 40
    monkeypatch.setattr(
        rebase_fastpath,
        "github_json",
        lambda _: {
            "workflow_runs": [
                {
                    "id": 7,
                    "head_sha": head,
                    "conclusion": "success",
                    "pull_requests": [],
                }
            ]
        },
    )
    assert (
        rebase_fastpath._successful_run("owner/repo", "lean_action_ci.yml", 42, head)
        is None
    )
    assert rebase_fastpath._successful_run(
        "owner/repo", "lean_action_ci.yml", 42, head, merged=True
    ) == {"id": 7, "head_sha": head, "conclusion": "success", "pull_requests": []}


def test_changed_pr_project_rejected(
    rebased: tuple[Path, str, str, str, str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """Edits to the PR's own proof require ordinary CI."""
    root, _, previous, base, _ = rebased
    _github(monkeypatch, previous)
    _run(root, "reset", "--hard", "HEAD^")
    subprocess.run(
        ["git", "merge", "--no-ff", "--no-commit", "main"],
        cwd=root,
        capture_output=True,
    )
    (root / "LeanPool/B.lean").write_text("module\npublic import LeanPool.C\n")
    (root / "LeanPool/projects.yml").write_text(
        "projects:\n  - slug: a\n  - slug: c\n  - slug: b\n"
    )
    _index(root)
    head = _commit(root, "merge and edit B")
    assert not rebase_fastpath.decision(
        root, "owner/repo", "lean_action_ci.yml", 42, head, base
    )["eligible"]


def test_main_build_input_change_rejected(
    rebased: tuple[Path, str, str, str, str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """A toolchain change must invalidate earlier results."""
    root, _, previous, _, _ = rebased
    _github(monkeypatch, previous)
    _run(root, "reset", "--hard", previous)
    _run(root, "checkout", "-q", "main")
    (root / "lean-toolchain").write_text("different toolchain")
    base = _commit(root, "bump toolchain")
    _run(root, "checkout", "-q", "pr")
    subprocess.run(
        ["git", "merge", "--no-ff", "--no-commit", "main"],
        cwd=root,
        capture_output=True,
    )
    (root / "LeanPool/projects.yml").write_text(
        "projects:\n  - slug: a\n  - slug: c\n  - slug: b\n"
    )
    _index(root)
    head = _commit(root, "merge new main")
    result = rebase_fastpath.decision(
        root, "owner/repo", "lean_action_ci.yml", 42, head, base
    )
    assert result["reason"] == "main changed shared build or validation inputs"


def test_main_edit_to_existing_lean_source_rejected(
    rebased: tuple[Path, str, str, str, str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """A changed dependency may invalidate a previous proof or axiom audit."""
    root, _, previous, _, _ = rebased
    _github(monkeypatch, previous)
    _run(root, "reset", "--hard", previous)
    _run(root, "checkout", "-q", "main")
    (root / "LeanPool/A.lean").write_text("module\n-- changed dependency\n")
    base = _commit(root, "modify A")
    _run(root, "checkout", "-q", "pr")
    subprocess.run(
        ["git", "merge", "--no-ff", "--no-commit", "main"],
        cwd=root,
        capture_output=True,
    )
    (root / "LeanPool/projects.yml").write_text(
        "projects:\n  - slug: a\n  - slug: c\n  - slug: b\n"
    )
    _index(root)
    head = _commit(root, "merge changed A")
    result = rebase_fastpath.decision(
        root, "owner/repo", "lean_action_ci.yml", 42, head, base
    )
    assert result["reason"] == "main edited existing Lean sources"


def test_changed_project_card_rejected(
    rebased: tuple[Path, str, str, str, str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """A bot merge cannot silently alter the PR's validated project card."""
    root, _, previous, base, _ = rebased
    _github(monkeypatch, previous)
    _run(root, "reset", "--hard", previous)
    subprocess.run(
        ["git", "merge", "--no-ff", "--no-commit", "main"],
        cwd=root,
        capture_output=True,
    )
    (root / "LeanPool/projects.yml").write_text(
        "projects:\n  - slug: a\n  - slug: c\n  - slug: b-edited\n"
    )
    _index(root)
    head = _commit(root, "merge with changed card")
    result = rebase_fastpath.decision(root, "owner/repo", "docs.yml", 42, head, base)
    assert result["reason"] == "project cards changed beyond the merge"


def test_project_archive_contains_only_pr_module(
    rebased: tuple[Path, str, str, str, str], tmp_path: Path
) -> None:
    """The reusable artifact excludes the rest of the large pool build."""
    root, _, _, base, head = rebased
    for project in ("A", "B", "C"):
        path = root / ".lake/build/lib/lean/LeanPool" / f"{project}.olean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(project)
    archive_path = tmp_path / "build.tar.gz"
    rebase_fastpath.pack(root, base, head, archive_path)
    with tarfile.open(archive_path, "r:gz") as archive:
        names = archive.getnames()
        manifest = json.load(archive.extractfile(rebase_fastpath.MANIFEST))
    assert manifest["projects"] == ["B"]
    assert ".lake/build/lib/lean/LeanPool/B.olean" in names
    assert ".lake/build/lib/lean/LeanPool/A.olean" not in names
    assert ".lake/build/lib/lean/LeanPool/C.olean" not in names


def test_restore_checks_sources_before_overlay(
    rebased: tuple[Path, str, str, str, str],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A changed project cannot consume an old olean artifact."""
    root, old_base, previous, _, _ = rebased
    compiled = root / ".lake/build/lib/lean/LeanPool/B.olean"
    compiled.parent.mkdir(parents=True)
    compiled.write_text("validated build")
    archive_path = tmp_path / "build.tar.gz"
    rebase_fastpath.pack(root, old_base, previous, archive_path)
    compiled.unlink()
    monkeypatch.setattr(
        rebase_fastpath,
        "github_json",
        lambda _: {
            "artifacts": [{"id": 8, "name": rebase_fastpath.ARTIFACT, "expired": False}]
        },
    )

    monkeypatch.setattr(
        rebase_fastpath,
        "download_artifact",
        lambda repository, artifact, destination: shutil.copy(
            archive_path, destination
        ),
    )
    source = root / "LeanPool/B.lean"
    original = source.read_text()
    source.write_text("module\n-- unvalidated edit\n")
    with pytest.raises(ValueError, match="project build inputs changed"):
        rebase_fastpath.restore(root, "owner/repo", 7, previous)
    assert not compiled.exists()
    source.write_text(original)
    rebase_fastpath.restore(root, "owner/repo", 7, previous)
    assert compiled.read_text() == "validated build"


def _write(root: Path, files: dict[str, str]) -> None:
    for name, content in files.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(content)


def test_needed_projects_follow_imports(tmp_path: Path) -> None:
    """A shard compiles what its projects import, however far away that is."""
    _write(
        tmp_path,
        {
            "LeanPool/A.lean": "module\npublic import LeanPool.A.Part\n",
            "LeanPool/A/Part.lean": "module\npublic meta import LeanPool.B.Deep\n",
            "LeanPool/B/Deep.lean": "module\nimport all LeanPool.C\nimport Mathlib\n",
            "LeanPool/C.lean": "module\npublic import LeanPool.A.Part\n",
            "LeanPool/AA.lean": "module\nimport LeanPool.D\n",
            "LeanPool/D.lean": "module\n",
        },
    )
    assert rebase_fastpath.needed_projects(tmp_path, "A") == {"A", "B", "C"}
    assert rebase_fastpath.needed_projects(tmp_path, "D AA") == {"AA", "D"}
    assert rebase_fastpath.needed_projects(tmp_path, "") == set()


@pytest.fixture
def packed(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> tuple[Path, Path, str]:
    """A checkout whose packed build of three projects is no longer in place."""
    root = tmp_path / "checkout"
    _write(root, dict.fromkeys(rebase_fastpath.PINNED_INPUTS, "pinned"))
    _run(root, "init", "-q")
    _run(root, "config", "user.name", "Test")
    _run(root, "config", "user.email", "test@example.com")
    base = _commit(root, "base")
    names = ("A", "A/Part", "AA", "B")
    _write(root, {f"LeanPool/{name}.lean": f"module -- {name}\n" for name in names})
    head = _commit(root, "add projects")
    outputs = {f".lake/build/lib/lean/LeanPool/{name}.olean": name for name in names}
    _write(root, outputs)
    archive = tmp_path / "build.tar.gz"
    rebase_fastpath.pack(root, base, head, archive)
    shutil.rmtree(root / ".lake")
    monkeypatch.setattr(
        rebase_fastpath,
        "github_json",
        lambda _: {
            "artifacts": [{"id": 8, "name": rebase_fastpath.ARTIFACT, "expired": False}]
        },
    )
    monkeypatch.setattr(
        rebase_fastpath,
        "download_artifact",
        lambda repository, artifact, destination: shutil.copy(archive, destination),
    )
    return root, archive, head


def _restored(root: Path) -> set[str]:
    build = root / ".lake/build/lib/lean/LeanPool"
    return {
        path.relative_to(build).with_suffix("").as_posix()
        for path in build.rglob("*.olean")
    }


def test_restore_unpacks_only_wanted_unchanged_modules(
    packed: tuple[Path, Path, str],
) -> None:
    """A shard needs a few projects of the many that a toolchain bump changes."""
    root, _, head = packed
    (root / "LeanPool/A/Part.lean").write_text("module -- edited by another merge\n")
    rebase_fastpath.restore(
        root, "owner/repo", 7, head, changed_sources=True, wanted_projects={"A"}
    )
    assert _restored(root) == {"A"}
    rebase_fastpath.restore(root, "owner/repo", 7, head, changed_sources=True)
    assert _restored(root) == {"A", "AA", "B"}
    assert not list((root / ".lake").glob("lean-project-stage-*"))


@pytest.mark.parametrize("damage", ["cut short", "wrong checksum"])
def test_restore_installs_nothing_from_a_damaged_archive(
    packed: tuple[Path, Path, str], damage: str
) -> None:
    """The archive is read once, so its checksum is known only after unpacking it."""
    root, archive, head = packed
    content = bytearray(archive.read_bytes())
    if damage == "cut short":
        del content[-20:]
    else:
        content[-8] ^= 1
    archive.write_bytes(content)
    with pytest.raises((subprocess.CalledProcessError, tarfile.TarError)):
        rebase_fastpath.restore(root, "owner/repo", 7, head, changed_sources=True)
    assert _restored(root) == set()


@pytest.mark.parametrize("missing_only", [False, True])
def test_deleted_file_does_not_count_as_missing(
    rebased: tuple[Path, str, str, str, str],
    monkeypatch: pytest.MonkeyPatch,
    missing_only: bool,
) -> None:
    """After a bump that deletes a file, every older PR would fetch its 37 GB."""
    root, _, previous, base, _ = rebased
    compiled = root / ".lake/build/lib/lean/LeanPool"
    _run(root, "checkout", "-q", base)
    (root / "LeanPool/C.lean").unlink()
    merged = _commit(root, "delete C, whose compiled output main never had")
    compiled.mkdir(parents=True)
    asked = []

    def read(endpoint: str) -> list[dict]:
        asked.append(endpoint)
        return []

    monkeypatch.setattr(rebase_fastpath, "github_json", read)
    rebase_fastpath.restore_new_main_projects(
        root, "owner/repo", previous, merged, missing_only=missing_only
    )
    commits = [] if missing_only else [base, merged]
    assert asked == [f"repos/owner/repo/commits/{commit}/pulls" for commit in commits]


@pytest.mark.parametrize("already_present", [False, True])
def test_new_main_project_reuses_its_merged_pr_artifact(
    rebased: tuple[Path, str, str, str, str],
    monkeypatch: pytest.MonkeyPatch,
    already_present: bool,
) -> None:
    """The main-cache gap need not force every waiting PR to compile the merger."""
    root, _, previous, base, _ = rebased
    if already_present:
        compiled = root / ".lake/build/lib/lean/LeanPool/C.olean"
        compiled.parent.mkdir(parents=True)
        compiled.write_text("main cache already contains this project")
    merged_head = "c" * 40
    restored = []

    def read(endpoint: str) -> list[dict]:
        assert endpoint == f"repos/owner/repo/commits/{base}/pulls"
        return [{"number": 99, "head": {"sha": merged_head}, "merged_at": "now"}]

    monkeypatch.setattr(rebase_fastpath, "github_json", read)
    monkeypatch.setattr(rebase_fastpath, "_successful_run", lambda *_, **__: {"id": 11})
    monkeypatch.setattr(rebase_fastpath, "_has_build_artifact", lambda *_: True)
    monkeypatch.setattr(
        rebase_fastpath,
        "restore",
        lambda *args: restored.append(args),
    )
    rebase_fastpath.restore_new_main_projects(
        root, "owner/repo", previous, base, missing_only=True
    )
    assert restored == (
        [] if already_present else [(root, "owner/repo", 11, merged_head)]
    )
