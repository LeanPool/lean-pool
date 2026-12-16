"""Check required metadata and lossless initialization."""

import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest
import yaml

from lean_pool.formalization import FILENAME, check

REPOSITORY = Path(__file__).resolve().parents[2]


@pytest.fixture
def project(tmp_path: Path) -> Path:
    """Set up a project whose entry module is deeper than its metadata."""
    pool = tmp_path / "LeanPool"
    (pool / "Example").mkdir(parents=True)
    (pool / "projects").mkdir()
    card = {
        "slug": "example",
        "title": "An example",
        "entry_module": "LeanPool.Example.Entry",
        "summary": "An example theorem.",
        "authors": ["A. Author", "Claude AI"],
        "license": "Apache-2.0",
        "msc": ["05C25"],
        "source": {"github_repo": "example/repo", "doi": "10.1000/example"},
        "provenance": "mix",
        "status": "verified",
        "main_declarations": ["Example.result"],
        "main_results": [{"declaration": "Example.result"}],
    }
    (pool / "projects" / "example.yaml").write_text(yaml.safe_dump(card))
    return pool / "Example" / FILENAME


def test_initialization_preserves_authorship_and_existing_edits(
    tmp_path: Path, project: Path
) -> None:
    """Use the card as a seed and preserve any files contributors already edited."""
    count, errors = check(tmp_path)
    assert count == 1
    assert errors and str(project) in errors[0]
    assert check(tmp_path, initialize=True) == (1, [])
    record = yaml.safe_load(project.read_text())
    assert record["project"]["authors"] == ["A. Author"]
    assert "Claude AI" in record["automation"]["notes"]
    assert record["sources"][0]["id"] == "https://doi.org/10.1000/example"
    assert record["status"]["main_results"] == [{"declaration": "Example.result"}]
    record["review"]["notes"] = "Curated follow-up."
    project.write_text(yaml.safe_dump(record))
    assert check(tmp_path, initialize=True) == (1, [])
    assert yaml.safe_load(project.read_text()) == record


def test_repository_permalink_is_upstream_provenance(
    tmp_path: Path, project: Path
) -> None:
    """Preserve a pinned upstream URL and distinguish it from a paper citation."""
    card_path = tmp_path / "LeanPool" / "projects" / "example.yaml"
    card = yaml.safe_load(card_path.read_text())
    upstream = "https://github.com/Example/repo/tree/0123456"
    card["source"] = {"github_repo": "example/repo", "url": upstream}
    card_path.write_text(yaml.safe_dump(card))

    assert check(tmp_path, initialize=True) == (1, [])
    record = yaml.safe_load(project.read_text())
    assert record["sources"][0]["id"] == upstream
    assert record["sources"][0]["relationship"] == "other"
    assert record["related_formalizations"][0]["id"] == upstream


@pytest.mark.parametrize(
    ("content", "diagnostic"),
    [
        ("version: v0.3\n", "version must be v0.4"),
        ("version: v0.4\nsources: []\n", "sources:"),
        ("version: v0.4\nversion: v0.4\n", "duplicate YAML field"),
        ("project: &project {name: *project}\n", "YAML aliases"),
    ],
)
def test_bad_metadata_is_rejected(
    tmp_path: Path, project: Path, content: str, diagnostic: str
) -> None:
    """Fail CI for malformed, ambiguous, or out-of-version records."""
    project.write_text(content)
    count, errors = check(tmp_path)
    assert count == 1
    assert any(diagnostic in error for error in errors)


def test_declarations_follow_the_card_and_keep_annotations(
    tmp_path: Path, project: Path
) -> None:
    """Detect missing, stale and repeated declarations without rewriting metadata."""
    assert check(tmp_path, initialize=True) == (1, [])
    card_path = tmp_path / "LeanPool" / "projects" / "example.yaml"
    card = yaml.safe_load(card_path.read_text())
    card["main_declarations"] = ["Example.renamed"]
    card["main_results"] = [
        {"declaration": "Example.renamed"},
        {"declaration": "Example.supporting"},
    ]
    card_path.write_text(yaml.safe_dump(card))
    record = yaml.safe_load(project.read_text())
    record["status"]["main_results"].append({"declaration": "Example.result"})
    project.write_text(yaml.safe_dump(record))

    _, errors = check(tmp_path)
    assert any(
        "missing from the manifest: Example.renamed, Example.supporting" in error
        for error in errors
    )
    assert any(
        "absent from the project card: Example.result" in error for error in errors
    )
    assert any(
        "duplicated in the manifest: Example.result" in error for error in errors
    )

    record["status"]["main_results"] = [
        {"declaration": "Example.supporting"},
        {"declaration": "Example.renamed", "file": "Example/Entry.lean"},
    ]
    curated = yaml.safe_dump(record)
    project.write_text(curated)
    assert check(tmp_path, initialize=True) == (1, [])
    assert project.read_text() == curated


def test_failed_render_can_be_retried(tmp_path: Path, project: Path) -> None:
    """Do not leave an empty manifest if the card cannot be rendered."""
    card_path = tmp_path / "LeanPool" / "projects" / "example.yaml"
    corrected = card_path.read_text()
    malformed = yaml.safe_load(corrected)
    del malformed["license"]
    card_path.write_text(yaml.safe_dump(malformed))

    count, errors = check(tmp_path, initialize=True)
    assert count == 1
    assert errors and "cannot initialize formalization.yaml" in errors[0]
    assert not project.exists()

    card_path.write_text(corrected)
    assert check(tmp_path, initialize=True) == (1, [])


def _git(directory: Path, *arguments: str, check: bool = True) -> str:
    return subprocess.run(
        ["git", *arguments], cwd=directory, capture_output=True, text=True, check=check
    ).stdout.strip()


@pytest.mark.parametrize(
    ("manifest_state", "decision", "agent_exit", "expected_error"),
    [
        ("valid", "accepted", 0, ""),
        ("missing", "accepted", 0, "does not commit"),
        ("stale", "accepted", 0, "did not validate"),
        ("valid", "declined", 0, "Import declined on significance"),
        ("valid", None, 0, "No final significance acceptance recorded"),
        ("valid", None, 7, "Agent exited with code 7"),
        ("valid", "accepted", 7, "Agent exited with code 7"),
    ],
)
def test_import_checks_committed_manifest_after_cleanup(
    tmp_path: Path,
    project: Path,
    manifest_state: str,
    decision: str | None,
    agent_exit: int,
    expected_error: str,
) -> None:
    """Exercise publication guards against a local remote with a fake agent."""
    assert check(tmp_path, initialize=True) == (1, [])
    imported = tmp_path / "source"
    imported.mkdir()
    card = yaml.safe_load((tmp_path / "LeanPool/projects/example.yaml").read_text())
    card.update(slug="imported", entry_module="LeanPool.Imported.Entry")
    (imported / "card.yaml").write_text(yaml.safe_dump(card))
    original = project.read_text()
    manifest = yaml.safe_load(original)
    manifest["review"]["notes"] = "Keep this upstream credit."
    if manifest_state == "stale":
        manifest["status"]["main_results"][0]["declaration"] = "Example.stale"
    if manifest_state != "missing":
        (imported / FILENAME).write_text(yaml.safe_dump(manifest))
    if decision is not None:
        (imported / "IMPORT_NOTES.md").write_text(
            f"# Import {decision} on significance\n\n"
            "1 imported line of Lean in this test fixture.\n"
        )

    checkout = tmp_path / "lean-pool"
    checkout.mkdir()
    shutil.move(tmp_path / "LeanPool", checkout)
    shutil.copy(REPOSITORY / "lean-toolchain", checkout)
    scripts = checkout / "scripts"
    scripts.mkdir()
    script = Path(shutil.copy(REPOSITORY / "scripts/import-formalization.sh", scripts))
    package = checkout / "python/lean_pool"
    package.mkdir(parents=True)
    for name in ("registry.py", "formalization.py", "schemas"):
        source = REPOSITORY / "python/lean_pool" / name
        if source.is_dir():
            shutil.copytree(source, package / name)
        else:
            shutil.copy(source, package)

    remote = tmp_path / "remote"
    remote.mkdir()
    _git(remote, "init", "--bare")
    _git(checkout, "init", "-b", "main")
    _git(checkout, "config", "user.name", "Import fixture")
    _git(checkout, "config", "user.email", "fixture@example.invalid")
    _git(checkout, "config", "commit.gpgsign", "false")
    _git(checkout, "add", ".")
    _git(checkout, "commit", "-m", "Prepare test fixture")
    _git(checkout, "remote", "add", "origin", str(remote))
    _git(checkout, "push", "origin", "main")

    binaries = tmp_path / "bin"
    binaries.mkdir()
    pr_created = tmp_path / "pr-created"
    commands = {
        "gh": (
            'if [ "$1" = pr ]; then\n'
            '  touch "$IMPORT_TEST_PR_CREATED"\n'
            '  echo "local test PR"\n'
            "fi"
        ),
        "lake": "exit 0",
        "uv": 'shift 5\nexec "$IMPORT_TEST_PYTHON" "$@"',
        "claude": (
            "mkdir -p LeanPool/Imported\n"
            'cp "$IMPORT_TEST_SOURCE/card.yaml" LeanPool/projects/imported.yaml\n'
            'if [ -f "$IMPORT_TEST_SOURCE/formalization.yaml" ]; then\n'
            '  cp "$IMPORT_TEST_SOURCE/formalization.yaml" LeanPool/Imported/\n'
            "fi\n"
            'if [ -f "$IMPORT_TEST_SOURCE/IMPORT_NOTES.md" ]; then\n'
            '  cp "$IMPORT_TEST_SOURCE/IMPORT_NOTES.md" .\n'
            "fi\n"
            'echo "example : True := trivial" > LeanPool/Imported/Draft.lean\n'
            'echo "out-of-scope change" > LeanPool/Example/formalization.yaml\n'
            f"exit {agent_exit}"
        ),
    }
    for name, body in commands.items():
        command = binaries / name
        command.write_text(f"#!/bin/sh\n{body}\n")
        command.chmod(0o755)

    branch = "refs/heads/import/imported"
    result = subprocess.run(
        [
            "bash",
            str(script),
            "test-repository",
            "--source-dir",
            str(imported),
            "--bumps-dir",
            str(tmp_path / "worktrees"),
            "--agent",
            "claude",
            "--slug",
            "imported",
            "--no-shared-packages",
        ],
        cwd=checkout,
        capture_output=True,
        text=True,
        env={
            **os.environ,
            "PATH": f"{binaries}{os.pathsep}{os.environ['PATH']}",
            "IMPORT_TEST_PYTHON": sys.executable,
            "IMPORT_TEST_SOURCE": str(imported),
            "IMPORT_TEST_PR_CREATED": str(pr_created),
        },
        timeout=30,
    )
    if not expected_error:
        assert result.returncode == 0, result.stderr
        assert pr_created.is_file()
        committed = _git(remote, "show", f"{branch}:LeanPool/Imported/{FILENAME}")
        assert yaml.safe_load(committed) == manifest
        assert _git(remote, "show", f"{branch}:LeanPool/Example/{FILENAME}") == (
            original.strip()
        )
    else:
        assert result.returncode != 0
        assert expected_error in result.stderr
        assert "Worktree left at" in result.stderr
        assert not pr_created.exists()
        assert not _git(remote, "show-ref", "--verify", branch, check=False)
        worktree = tmp_path / "worktrees/lean-pool-imported"
        assert (worktree / "LeanPool/Imported/Draft.lean").is_file()
