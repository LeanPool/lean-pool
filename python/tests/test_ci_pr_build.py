"""Reusing compiled PR files must preserve ordinary builds and dependency failures."""

from __future__ import annotations

import io
import json
import os
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path

import pytest

from lean_pool import (
    build_time_limits,
    challenges,
    ci_artifacts,
    ci_pr_build,
    queue_build,
    rebase_fastpath,
    slim_setup,
)
from lean_pool.validation_cache import read_receipts, write_receipts

TOOLCHAIN = (Path(__file__).resolve().parents[2] / "lean-toolchain").read_text().strip()


def _lake() -> Path:
    toolchain = TOOLCHAIN.replace("/", "--").replace(":", "---")
    executable = Path.home() / ".elan/toolchains" / toolchain / "bin/lake"
    if not executable.is_file():
        if os.environ.get("LEAN_POOL_REQUIRE_TEST_TOOLCHAIN") == "1":
            pytest.fail(f"required pinned Lean toolchain unavailable: {TOOLCHAIN}")
        pytest.skip("pinned Lean toolchain unavailable")
    return executable


def _git(root: Path, *arguments: str) -> str:
    return subprocess.check_output(["git", *arguments], cwd=root, text=True).strip()


def _commit(root: Path, message: str) -> str:
    _git(root, "add", ".")
    _git(root, "commit", "-qm", message)
    return _git(root, "rev-parse", "HEAD")


@pytest.fixture
def repository(tmp_path: Path) -> tuple[Path, str, str]:
    """A previous PR build remains unchanged while main edits its dependency."""
    root = tmp_path / "repo"
    root.mkdir()
    _git(root, "init", "-q", "-b", "main")
    _git(root, "config", "user.email", "test@example.com")
    _git(root, "config", "user.name", "Test")
    (root / ".gitignore").write_text(".lake/\n*.tar.gz\n")
    (root / "LeanPool").mkdir()
    (root / "LeanPool/A.lean").write_text(
        "module\n@[expose] public def value : Nat := 1\n"
    )
    (root / "LeanPool/projects.yml").write_text("projects:\n  - slug: a\n")
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    (root / "lakefile.toml").write_text(
        'name = "fixture"\nrequiresModuleSystem = true\n'
        '\n[[lean_lib]]\nname = "LeanPool"\n'
    )
    (root / "python/lean_pool").mkdir(parents=True)
    (root / "python/lean_pool/build_time_limits.py").write_text("LIMIT = 600\n")
    (root / "lake-manifest.json").write_text(
        json.dumps(
            {
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [],
                "name": "fixture",
                "lakeDir": ".lake",
            }
        )
    )
    base = _commit(root, "base")
    _git(root, "checkout", "-qb", "pr")
    (root / "LeanPool/B.lean").write_text(
        "module\npublic import LeanPool.A\n\n"
        "public theorem value_one : value = 1 := rfl\n"
    )
    (root / "LeanPool/projects.yml").write_text("projects:\n  - slug: a\n  - slug: b\n")
    previous = _commit(root, "add B")
    return root, base, previous


def _download(monkeypatch, archive: Path, previous: str) -> list[str]:
    payload = io.BytesIO()
    with zipfile.ZipFile(payload, "w") as wrapper:
        wrapper.writestr(rebase_fastpath.ARCHIVE, archive.read_bytes())
    calls = []
    original_run = subprocess.run

    def api(endpoint):
        calls.append(endpoint)
        if "/runs?" in endpoint:
            return {
                "workflow_runs": [
                    {
                        "id": 7,
                        "head_sha": previous,
                        "conclusion": "success",
                        "pull_requests": [{"number": 42}],
                    }
                ]
            }
        if "/artifacts?" in endpoint:
            return {
                "artifacts": [
                    {"id": 8, "name": rebase_fastpath.ARTIFACT, "expired": False}
                ]
            }
        if endpoint.endswith("/pulls"):
            return []
        pytest.fail(f"unexpected API request: {endpoint}")

    def run(command, **kwargs):
        if command[:2] == ["gh", "api"]:
            kwargs["stdout"].write(payload.getvalue())
            return subprocess.CompletedProcess(command, 0)
        return original_run(command, **kwargs)

    monkeypatch.setattr(rebase_fastpath, "github_json", api)
    monkeypatch.setattr(subprocess, "run", run)
    return calls


def _archive(root: Path, base: str, previous: str) -> tuple[Path, Path]:
    compiled = root / ".lake/build/lib/lean/LeanPool/B.olean"
    compiled.parent.mkdir(parents=True, exist_ok=True)
    compiled.write_text("prior compiled B")
    archive = root / "build.tar.gz"
    rebase_fastpath.pack(root, base, previous, archive)
    compiled.unlink()
    return archive, compiled


def test_lake_project_verifier_overlay_replays_without_recompilation(repository):
    """A real project-only verifier artifact layers on main's unchanged traces."""
    root, base, head = repository
    lake = _lake()
    subprocess.run(
        [str(lake), "build", "LeanPool.B"], cwd=root, check=True, capture_output=True
    )
    shared = root / ".lake/build/lib/lean/LeanPool/A.olean"
    shared_time = shared.stat().st_mtime_ns
    archive = root / "verifier.tar.gz"
    ci_artifacts.pack_build(root, archive, base=base, head=head)
    build = root / ".lake/build"
    for path in build.rglob("B.*"):
        path.unlink()
    assert ci_artifacts.restore_build(root, archive)
    compiled = build / "lib/lean/LeanPool/B.olean"
    compiled_time = compiled.stat().st_mtime_ns
    subprocess.run(
        [str(lake), "build", "LeanPool.B"], cwd=root, check=True, capture_output=True
    )
    assert shared.stat().st_mtime_ns == shared_time
    assert compiled.stat().st_mtime_ns == compiled_time


def _write_challenge_project(root: Path, name: str, prefix: str = ""):
    project = root / "LeanPool" / name
    project.mkdir()
    original = project / "Original.lean"
    declaration = "∀ (α : Type u) (x : α), x = x"
    original.write_text(
        f"module\n\npublic theorem {prefix}original : {declaration} := fun _ _ => rfl\n"
        f"public theorem {prefix}alternate : {declaration} := fun _ _ => rfl\n"
        f"public def {prefix}supplemental : True := True.intro\n"
    )
    (project / "Imports.lean").write_text(
        f"module\npublic import LeanPool.{name}.Original\n"
        f"public import LeanPool.{name}.Submission\n"
    )
    header = (
        f"module\npublic import LeanPool.{name}.Original\n"
        "public meta import LeanPoolLinters.Challenge\n\nchallenge_pair\n\n"
    )
    challenge = project / "Challenge.lean"
    submission = project / "Submission.lean"

    def write_pair(statement: str, proof: str, extra: str = "") -> None:
        prefix = header + f"public theorem exercise : {statement} := "
        challenge.write_text(prefix + "sorry\n" + extra)
        submission.write_text(prefix + proof + "\n" + extra)

    write_pair(declaration, prefix + "original")
    return original, declaration, write_pair


def _build(root: Path, *targets: str) -> None:
    subprocess.run(
        [str(_lake()), "build", *targets],
        cwd=root,
        capture_output=True,
        check=True,
    )


@pytest.fixture
def built_challenge_pair(repository, monkeypatch):
    """Compile a universe-polymorphic exercise against the real checker."""
    root, base, _ = repository
    lake = _lake()
    monkeypatch.setenv("PATH", str(lake.parent), prepend=os.pathsep)
    source = Path(__file__).resolve().parents[2]
    checker = root / challenges.CHECKER
    checker.parent.mkdir(parents=True)
    shutil.copyfile(source / challenges.CHECKER, checker)
    plugin = Path("LeanPoolLinters/Challenge.lean")
    (root / plugin).parent.mkdir()
    shutil.copyfile(source / "scripts/ci" / plugin, root / plugin)
    with (root / "lakefile.toml").open("a") as configuration:
        configuration.write('\n[[lean_lib]]\nname = "LeanPoolLinters"\n')
    original, declaration, write_pair = _write_challenge_project(root, "Exercise")
    head = _commit(root, "add the exercise pair")
    _build(root, "LeanPool.Exercise.Imports")
    return root, base, head, original, declaration, write_pair


def test_lake_challenge_pair_receipts(built_challenge_pair, monkeypatch):
    """Reuse successful checks across a rebase and recheck changed inputs."""
    root, base, head, original, _, _ = built_challenge_pair
    projects = {"Exercise": ["original"]}
    assert challenges.check_pairs(root, projects) == ([], 0)
    assert challenges.check_pairs(root, projects) == ([], 1)

    archive = root / "pair-build.tar.gz"
    rebase_fastpath.pack(root, base, head, archive)
    cache = root / challenges.PAIR_CACHE
    (cache / "passes.json").unlink()
    other_key = f"challenge:LeanPool.Other.Submission:{'a' * 64}"
    write_receipts(
        cache,
        {
            other_key: {
                "fingerprint": "a" * 64,
                "modules": ["LeanPool.Other.Submission"],
                "passed": True,
            }
        },
    )
    _download(monkeypatch, archive, head)
    rebase_fastpath.restore(root, "LeanPool/lean-pool", 7, head)
    assert other_key in read_receipts(cache / "passes.json")
    assert challenges.check_pairs(root, projects) == ([], 1)

    original.write_text(original.read_text() + "\n-- changed import\n")
    assert challenges.check_pairs(root, projects) == ([], 0)
    assert challenges.check_pairs(root, {"Exercise": ["alternate"]})[0]

    checker = root / challenges.CHECKER
    checker.write_text(checker.read_text() + "\n-- changed checker\n")
    assert challenges.check_pairs(root, projects) == ([], 0)


def test_lake_challenge_receipt_checks_rebuilt_imports(built_challenge_pair):
    """A pass computed with an old olean must expire after rebuilding it."""
    root, _, _, original, _, _ = built_challenge_pair
    projects = {"Exercise": ["original", "supplemental"]}
    assert challenges.check_pairs(root, projects) == ([], 0)

    original.write_text(
        original.read_text().replace("def supplemental", "theorem supplemental")
    )
    assert not challenges.check_pair(root, "Exercise", projects["Exercise"])
    assert challenges.check_pairs(root, projects) == ([], 0)

    _build(root, "LeanPool.Exercise.Imports")
    errors, hits = challenges.check_pairs(root, projects)
    assert hits == 0
    assert len(errors) == 1 and "expected proofs for the card theorems" in errors[0]
    assert "supplemental" in errors[0]


def test_lake_partial_restore_reuses_only_unchanged_challenge(
    built_challenge_pair, monkeypatch
):
    """An ordinary PR restore carries both candidates and rechecks the edit."""
    root, base, _, _, declaration, write_pair = built_challenge_pair
    _write_challenge_project(root, "SecondExercise", prefix="second_")
    _build(root, "LeanPool.SecondExercise.Imports")
    old_head = _commit(root, "add a second exercise pair")
    projects = {"Exercise": ["original"], "SecondExercise": ["second_original"]}
    assert challenges.check_pairs(root, projects) == ([], 0)
    archive = root / "pair-build.tar.gz"
    rebase_fastpath.pack(root, base, old_head, archive)

    write_pair(declaration, "alternate")
    _commit(root, "change the first submission's reference")
    (root / challenges.PAIR_CACHE / "passes.json").unlink()
    _download(monkeypatch, archive, old_head)
    rebase_fastpath.restore(
        root, "LeanPool/lean-pool", 7, old_head, changed_sources=True
    )
    _build(root, "LeanPool.Exercise.Imports", "LeanPool.SecondExercise.Imports")
    errors, hits = challenges.check_pairs(root, projects)
    assert hits == 1
    assert len(errors) == 1 and errors[0].startswith("Exercise:")
    assert "not an existing card theorem" in errors[0]


def test_lake_older_challenge_receipt_does_not_shadow_match(
    built_challenge_pair, monkeypatch
):
    """An unrelated artifact may carry an older receipt for the same pair."""
    root, _, exercise_head, original, _, _ = built_challenge_pair
    projects = {"Exercise": ["original"]}
    assert challenges.check_pairs(root, projects) == ([], 0)
    other = root / "LeanPool/B.lean"
    other.write_text(other.read_text() + "\n-- unrelated PR change\n")
    other_head = _commit(root, "edit an unrelated project")
    _build(root, "LeanPool.B")
    older = root / "older.tar.gz"
    rebase_fastpath.pack(root, exercise_head, other_head, older)

    original.write_text(original.read_text() + "\n-- newer exercise source\n")
    newest = _commit(root, "revise exercise source")
    _build(root, "LeanPool.Exercise.Imports")
    assert challenges.check_pairs(root, projects) == ([], 0)
    matching = root / "matching.tar.gz"
    rebase_fastpath.pack(root, other_head, newest, matching)
    (root / challenges.PAIR_CACHE / "passes.json").unlink()

    for archive, head in [(matching, newest), (older, other_head)]:
        with monkeypatch.context() as download:
            _download(download, archive, head)
            rebase_fastpath.restore(root, "LeanPool/lean-pool", 7, head)
    assert challenges.check_pairs(root, projects) == ([], 1)


def test_lake_challenge_pair_rejects_invalid_sources(built_challenge_pair):
    """Reject changes to the statement, universe, proof reference, or commands."""
    root, _, _, _, declaration, write_pair = built_challenge_pair
    declarations = ["original"]
    assert not challenges.check_pair(root, "Exercise", declarations)
    for statement, proof, extra, expected in [
        (declaration, "alternate", "", "not an existing card theorem"),
        (declaration.replace("Type u", "Type"), "original", "", "full type"),
        (declaration, "original", "def unexpected := 0\n", "unexpected command"),
        (declaration, "by exact original", "", "must be a single identifier"),
    ]:
        write_pair(statement, proof, extra)
        assert expected in challenges.check_pair(root, "Exercise", declarations)

    write_pair(declaration, "original")
    challenge = root / "LeanPool/Exercise/Challenge.lean"
    challenge.write_text(challenge.read_text().replace("x = x", "True"))
    assert "differ only at their proof terms" in challenges.check_pair(
        root, "Exercise", declarations
    )


def test_metadata_edit_reuses_build_without_skipping_validation(
    repository, monkeypatch
):
    """Metadata edits retain compiled Lean files without writing validation receipts."""
    root, base, previous = repository
    archive, compiled = _archive(root, base, previous)
    (root / "LeanPool/projects.yml").write_text(
        "projects:\n  - slug: a\n  - slug: b\n    description: revised\n"
    )
    head = _commit(root, "revise description")
    _download(monkeypatch, archive, previous)
    assert ci_pr_build.restore_prior_build(root, "owner/repo", 42, "pr", head, base)
    assert compiled.read_text() == "prior compiled B"
    assert (
        (root / "LeanPool/projects.yml").read_text().endswith("description: revised\n")
    )
    assert not (root / ".lake/validation-cache").exists()


@pytest.mark.parametrize(
    ("path", "reused"),
    [("LeanPool/B.lean", False), ("LeanPool/B/Added.lean", True)],
)
def test_changed_sources_restore_only_unchanged_modules(
    repository, monkeypatch, path, reused
):
    """An edited module is left for Lake to compile; untouched ones are restored."""
    root, base, previous = repository
    archive, compiled = _archive(root, base, previous)
    target = root / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("module\n-- edited\n")
    head = _commit(root, "edit source")
    _download(monkeypatch, archive, previous)
    assert ci_pr_build.restore_prior_build(root, "owner/repo", 42, "pr", head, base)
    assert compiled.exists() == reused


@pytest.mark.parametrize(
    ("path", "reused"),
    [("LeanPool/B.lean", False), ("LeanPool/B/Added.lean", True)],
)
def test_a_queue_group_keeps_what_another_merge_left_unchanged(
    repository, monkeypatch, path, reused
):
    """One edit on main must not cost a queued toolchain bump its whole build."""
    root, base, previous = repository
    archive, compiled = _archive(root, base, previous)
    target = root / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("module\n-- edited by another pull request\n")
    _commit(root, "another pull request")
    _download(monkeypatch, archive, previous)
    candidate = {"run": 7, "head": previous, "base": base}
    assert queue_build.reuse_build(root, "owner/repo", candidate, ["B"])
    assert compiled.exists() == reused


def test_deleted_module_output_is_not_restored(repository, monkeypatch):
    """Compiled output of a module the PR has since removed stays out of the build."""
    root, base, previous = repository
    (root / "LeanPool/B").mkdir()
    (root / "LeanPool/B/Extra.lean").write_text("module\n")
    previous = _commit(root, "add Extra")
    extra = root / ".lake/build/lib/lean/LeanPool/B/Extra.olean"
    extra.parent.mkdir(parents=True)
    extra.write_text("prior compiled Extra")
    archive, compiled = _archive(root, base, previous)
    extra.unlink()
    _git(root, "rm", "-q", "LeanPool/B/Extra.lean")
    head = _commit(root, "remove Extra")
    _download(monkeypatch, archive, previous)
    assert ci_pr_build.restore_prior_build(root, "owner/repo", 42, "pr", head, base)
    assert compiled.exists() and not extra.exists()


@pytest.mark.parametrize(
    "path",
    [
        "lean-toolchain",
        "lake-manifest.json",
        "lakefile.toml",
        "python/lean_pool/build_time_limits.py",
    ],
)
def test_changed_settings_avoid_download(repository, monkeypatch, path):
    """Changed build settings fall back before any artifact download."""
    root, base, previous = repository
    archive, compiled = _archive(root, base, previous)
    target = root / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("changed input\n")
    head = _commit(root, "edit input")
    calls = _download(monkeypatch, archive, previous)
    assert not ci_pr_build.restore_prior_build(root, "owner/repo", 42, "pr", head, base)
    assert not compiled.exists()
    assert not any("/artifacts" in endpoint for endpoint in calls)


def test_latest_failed_attempt_and_other_pr_are_not_sources(monkeypatch):
    """Only the latest successful attempt of each head belonging to this PR is used."""
    runs = [
        {
            "id": 10,
            "head_sha": "current",
            "conclusion": None,
            "pull_requests": [{"number": 42}],
        },
        {
            "id": 9,
            "head_sha": "a",
            "conclusion": "failure",
            "pull_requests": [{"number": 42}],
        },
        {
            "id": 8,
            "head_sha": "a",
            "conclusion": "success",
            "pull_requests": [{"number": 42}],
        },
        {
            "id": 7,
            "head_sha": "b",
            "conclusion": "success",
            "pull_requests": [{"number": 99}],
        },
        {"id": 6, "head_sha": "c", "conclusion": "success", "pull_requests": []},
        {
            "id": 5,
            "head_sha": "d",
            "conclusion": "success",
            "pull_requests": [{"number": 42}],
        },
    ]
    monkeypatch.setattr(
        rebase_fastpath, "github_json", lambda _: {"workflow_runs": runs}
    )
    assert list(ci_pr_build.prior_runs("owner/repo", 42, "pr", 10)) == [runs[-1]]


def test_unrelated_history_does_not_download(repository, monkeypatch):
    """A successful run on unrelated history cannot supply compiled artifacts."""
    root, base, previous = repository
    _git(root, "checkout", "-q", "main")
    (root / "LeanPool/A.lean").write_text("module\n-- other branch\n")
    unrelated = _commit(root, "other history")
    _git(root, "checkout", "-q", "pr")
    monkeypatch.setattr(
        ci_pr_build, "prior_runs", lambda *args: [{"id": 7, "head_sha": unrelated}]
    )
    monkeypatch.setattr(
        rebase_fastpath, "restore", lambda *args: pytest.fail("unexpected download")
    )
    assert not ci_pr_build.restore_prior_build(
        root, "owner/repo", 42, "pr", previous, base
    )


def test_missing_artifact_preserves_existing_build(repository, monkeypatch):
    """An expired or absent artifact leaves the restored main cache intact."""
    root, base, previous = repository
    compiled = root / ".lake/build/lib/lean/LeanPool/B.olean"
    compiled.parent.mkdir(parents=True)
    compiled.write_text("existing build")
    monkeypatch.setattr(
        ci_pr_build, "prior_runs", lambda *args: [{"id": 7, "head_sha": previous}]
    )
    monkeypatch.setattr(rebase_fastpath, "github_json", lambda _: {"artifacts": []})
    assert not ci_pr_build.restore_prior_build(
        root, "owner/repo", 42, "pr", previous, base
    )
    assert compiled.read_text() == "existing build"


def test_api_failure_leaves_normal_build_path(monkeypatch):
    """Unavailable GitHub evidence cannot prevent the ordinary build from running."""
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "reuse",
            "--number",
            "42",
            "--branch",
            "pr",
            "--head",
            "a" * 40,
            "--base",
            "b" * 40,
        ],
    )

    def unavailable(*args):
        raise subprocess.CalledProcessError(1, "gh")

    monkeypatch.setattr(ci_pr_build, "prior_runs", unavailable)
    ci_pr_build.main()


def test_lake_rebuilds_changed_dependency_and_rejects_invalid_proof(
    repository, monkeypatch
):
    """A real old olean cannot conceal a proof broken by a changed imported module."""
    root, base, previous = repository
    lake = _lake()
    subprocess.run(
        [str(lake), "build", "LeanPool.B"], cwd=root, check=True, capture_output=True
    )
    archive = root / "build.tar.gz"
    rebase_fastpath.pack(root, base, previous, archive)
    shutil.rmtree(root / ".lake/build")
    _git(root, "checkout", "-q", "main")
    (root / "LeanPool/A.lean").write_text(
        "module\n@[expose] public def value : Nat := 2\n"
    )
    changed_base = _commit(root, "change dependency")
    _git(root, "checkout", "-q", "pr")
    _git(root, "merge", "--no-edit", "main")
    head = _git(root, "rev-parse", "HEAD")
    _download(monkeypatch, archive, previous)
    assert ci_pr_build.restore_prior_build(
        root, "owner/repo", 42, "pr", head, changed_base
    )
    result = subprocess.run(
        [str(lake), "build", "LeanPool.B"], cwd=root, capture_output=True, text=True
    )
    assert result.returncode != 0
    assert "LeanPool.B" in result.stdout + result.stderr
    assert "rfl" in result.stdout + result.stderr


def test_lake_replays_and_rebuilds_after_setup_files_are_slimmed(repository):
    """Slimmed compiler inputs neither force rebuilds nor hide a changed import."""
    root, _, _ = repository
    lake = _lake()
    subprocess.run(
        [str(lake), "build", "LeanPool.B"], cwd=root, check=True, capture_output=True
    )
    assert any(outcome.rewritten for outcome in slim_setup.slim_build(root, 1))
    setup = json.loads((root / ".lake/build/ir/LeanPool/B.setup.json").read_text())
    assert setup["importArts"] == {"LeanPool.A": []}
    replay = subprocess.run(
        [str(lake), "build", "--no-build", "LeanPool.B"],
        cwd=root,
        capture_output=True,
        text=True,
    )
    assert replay.returncode == 0, replay.stdout + replay.stderr
    (root / "LeanPool/A.lean").write_text(
        "module\n@[expose] public def value : Nat := 2\n"
    )
    result = subprocess.run(
        [str(lake), "build", "LeanPool.B"], cwd=root, capture_output=True, text=True
    )
    assert result.returncode != 0
    assert "rfl" in result.stdout + result.stderr


def _timed_build(lake: Path, root: Path, base: str) -> tuple[int, str]:
    """Run the workflow's prepare, build and check sequence on both PR modules."""
    assert build_time_limits.prepare(base, root) == 0
    result = subprocess.run(
        [str(lake), "build", "LeanPool.B", "LeanPool.C"],
        cwd=root,
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    log = root / "lean-build.log"
    log.write_text(result.stdout + result.stderr)
    return build_time_limits.check(log, base, root, 600), log.read_text()


def test_lake_recompiles_only_the_edited_module_of_an_earlier_pr_build(
    repository, monkeypatch
):
    """A later push compiles and times its edit; untouched modules keep their times."""
    root, base, _ = repository
    lake = _lake()
    (root / "LeanPool/C.lean").write_text("module\npublic def other : Nat := 3\n")
    previous = _commit(root, "add C")
    status, log = _timed_build(lake, root, base)
    assert status == 0 and "Built LeanPool.B" in log and "Built LeanPool.C" in log
    archive = root / "build.tar.gz"
    rebase_fastpath.pack(root, base, previous, archive)
    shutil.rmtree(root / ".lake/build")
    (root / "LeanPool/C.lean").write_text("module\npublic def other : Nat := 4\n")
    head = _commit(root, "edit C")
    _download(monkeypatch, archive, previous)
    assert ci_pr_build.restore_prior_build(root, "owner/repo", 42, "pr", head, base)
    status, log = _timed_build(lake, root, base)
    assert status == 0
    assert "Built LeanPool.C" in log and "Built LeanPool.B" not in log
    assert build_time_limits.recorded_seconds(root, "LeanPool/B.lean") is not None


def test_lake_output_restored_without_a_recorded_time_is_recompiled(
    repository, monkeypatch
):
    """Restored output that no CI run timed cannot satisfy the build-time gate."""
    root, base, previous = repository
    lake = _lake()
    subprocess.run(
        [str(lake), "build", "LeanPool.B"], cwd=root, check=True, capture_output=True
    )
    archive = root / "build.tar.gz"
    rebase_fastpath.pack(root, base, previous, archive)
    shutil.rmtree(root / ".lake/build")
    _download(monkeypatch, archive, previous)
    assert ci_pr_build.restore_prior_build(root, "owner/repo", 42, "pr", previous, base)
    assert (root / ".lake/build/lib/lean/LeanPool/B.olean").is_file()
    assert build_time_limits.prepare(base, root) == 0
    assert not (root / ".lake/build/lib/lean/LeanPool/B.olean").exists()


def test_lake_keeps_unchanged_proof_after_metadata_edit(repository, monkeypatch):
    """Lake accepts matching artifacts without recompiling unchanged proofs."""
    root, base, previous = repository
    lake = _lake()
    subprocess.run(
        [str(lake), "build", "LeanPool.B"], cwd=root, check=True, capture_output=True
    )
    archive = root / "build.tar.gz"
    rebase_fastpath.pack(root, base, previous, archive)
    shutil.rmtree(root / ".lake/build")
    (root / "LeanPool/projects.yml").write_text("projects: []\n")
    head = _commit(root, "metadata update")
    _download(monkeypatch, archive, previous)
    assert ci_pr_build.restore_prior_build(root, "owner/repo", 42, "pr", head, base)
    compiled = root / ".lake/build/lib/lean/LeanPool/B.olean"
    before = compiled.stat().st_mtime_ns
    result = subprocess.run(
        [str(lake), "build", "LeanPool.B"], cwd=root, capture_output=True, text=True
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert compiled.stat().st_mtime_ns == before


def test_untracked_added_source_gets_no_restored_output(repository, monkeypatch):
    """An added source has no earlier output; its unchanged neighbours are reused."""
    root, base, previous = repository
    archive, compiled = _archive(root, base, previous)
    added = root / "LeanPool/B/Added.lean"
    added.parent.mkdir()
    added.write_text("module\n")
    _download(monkeypatch, archive, previous)
    assert ci_pr_build.restore_prior_build(root, "owner/repo", 42, "pr", previous, base)
    assert compiled.read_text() == "prior compiled B"
    assert not list((root / ".lake/build").rglob("Added.*"))


def test_broken_archive_preserves_existing_build(repository, monkeypatch):
    """An unreadable project archive leaves existing compiled files intact."""
    root, base, previous = repository
    archive, compiled = _archive(root, base, previous)
    archive.write_bytes(b"broken archive")
    compiled.write_text("existing build")
    _download(monkeypatch, archive, previous)
    assert not ci_pr_build.restore_prior_build(
        root, "owner/repo", 42, "pr", previous, base
    )
    assert compiled.read_text() == "existing build"


def test_main_recovery_failure_still_reuses_pr_build(repository, monkeypatch):
    """Missing merged-project evidence does not block a matching own build."""
    root, base, previous = repository
    archive, compiled = _archive(root, base, previous)
    _download(monkeypatch, archive, previous)

    def unavailable(*args, **kwargs):
        raise ValueError("merged artifact unavailable")

    monkeypatch.setattr(rebase_fastpath, "restore_new_main_projects", unavailable)
    assert ci_pr_build.restore_prior_build(root, "owner/repo", 42, "pr", previous, base)
    assert compiled.read_text() == "prior compiled B"


def test_own_build_can_be_restored_without_merged_projects(repository, monkeypatch):
    """A job that builds only this PR's projects downloads no other PR's build."""
    root, base, previous = repository
    archive, compiled = _archive(root, base, previous)
    _download(monkeypatch, archive, previous)
    requested = []
    monkeypatch.setattr(
        rebase_fastpath,
        "restore_new_main_projects",
        lambda *args, **kwargs: requested.append(args),
    )
    arguments = (root, "owner/repo", 42, "pr", previous, base)
    assert ci_pr_build.restore_prior_build(*arguments, merged_projects=False)
    assert compiled.read_text() == "prior compiled B"
    assert not requested
    assert ci_pr_build.restore_prior_build(*arguments)
    assert len(requested) == 1


def test_older_successful_run_found_on_later_page(monkeypatch):
    """Long PR histories remain reusable without reviving a superseded failure."""
    newer = [
        {
            "id": 1000 + number,
            "head_sha": f"{number:040x}",
            "conclusion": "failure",
            "pull_requests": [{"number": 42}],
        }
        for number in range(100)
    ]
    older = [
        {
            "id": 2,
            "head_sha": newer[0]["head_sha"],
            "conclusion": "success",
            "pull_requests": [{"number": 42}],
        },
        {
            "id": 1,
            "head_sha": "a" * 40,
            "conclusion": "success",
            "pull_requests": [{"number": 42}],
        },
    ]
    calls = []

    def read(endpoint):
        calls.append(endpoint)
        return {"workflow_runs": older if "page=2" in endpoint else newer}

    monkeypatch.setattr(rebase_fastpath, "github_json", read)
    assert list(ci_pr_build.prior_runs("owner/repo", 42, "pr", 0)) == [older[-1]]
    assert len(calls) == 2


def test_failed_extraction_never_overlays_partial_files(repository, monkeypatch):
    """A late extraction error cannot overwrite any of the existing build."""
    root, base, previous = repository
    archive, compiled = _archive(root, base, previous)
    compiled.write_text("existing build")
    _download(monkeypatch, archive, previous)

    def interrupted(archive, path, **kwargs):
        partial = Path(path) / compiled.relative_to(root)
        partial.parent.mkdir(parents=True, exist_ok=True)
        partial.write_text("partial extraction")
        raise OSError("simulated extraction failure")

    monkeypatch.setattr(rebase_fastpath.tarfile.TarFile, "extractall", interrupted)
    assert not ci_pr_build.restore_prior_build(
        root, "owner/repo", 42, "pr", previous, base
    )
    assert compiled.read_text() == "existing build"


def test_required_toolchain_cannot_be_silently_skipped(monkeypatch):
    """The real-Lean CI lane must fail if its installed toolchain is absent."""
    monkeypatch.setenv("LEAN_POOL_REQUIRE_TEST_TOOLCHAIN", "1")
    monkeypatch.setattr(Path, "is_file", lambda path: False)
    with pytest.raises(pytest.fail.Exception, match="required pinned Lean"):
        _lake()


def test_lake_exposition_embedded_names_preserve_semantics_without_dag_replay(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The required pinned-Lean lane exercises the actual shared-expression oracle."""
    root = Path(__file__).resolve().parents[2]
    lean = _lake().with_name("lean")
    script = root / "scripts/exposition/Extract.lean"
    subprocess.run(
        [str(lean), "-j2", "-o", str(tmp_path / "Extract.olean"), script.name],
        cwd=script.parent,
        capture_output=True,
        text=True,
        check=True,
        timeout=60,
    )
    monkeypatch.setenv("LEAN_PATH", str(tmp_path))
    result = subprocess.run(
        [str(lean), "-j2", str(script.parent / "tests/EmbeddedNames.lean")],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
        timeout=30,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert (
        "embedded-name semantics and shared-expression regression passed"
        in result.stdout
    )
