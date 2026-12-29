"""Check challenge path coverage and the scope of the proof-hole exception."""

import sys
from pathlib import Path

import pytest

from lean_pool import challenges
from lean_pool.challenges import path_errors
from lean_pool.indexes import project_modules
from lean_pool.quality import FILE_HEADERS_DOC, _scan_source
from lean_pool.validation_cache import pool_units


def _forbidden(root: Path, path: Path) -> list[str]:
    """Messages for one source, without the header error these stubs all have."""
    errors = _scan_source(root, path).errors
    return [error.message for error in errors if FILE_HEADERS_DOC not in error.message]


def test_pair_coverage_reports_missing_and_nested_files(tmp_path: Path) -> None:
    """The paired filenames are reserved at registered project roots."""
    project = tmp_path / "LeanPool" / "Example"
    (project / "Nested").mkdir(parents=True)
    (project / "Challenge.lean").touch()
    (project / "Nested" / "Challenge.lean").touch()
    assert path_errors(tmp_path, {"Example"}) == [
        "LeanPool/Example/Submission.lean: missing required challenge pair file",
        "LeanPool/Example/Nested/Challenge.lean: reserved filename outside a "
        "registered project root",
    ]
    (project / "Nested" / "Challenge.lean").unlink()
    (project / "Submission.lean").touch()
    assert not path_errors(tmp_path, {"Example"})


def test_scoped_run_checks_every_path_but_only_its_own_pairs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A missing file of another project still fails a run for one project."""
    cards = [
        {"entry_module": f"LeanPool.{name}", "main_declarations": [f"{name}.main"]}
        for name in ("A", "B")
    ]
    for name in ("A", "B"):
        (tmp_path / "LeanPool" / name).mkdir(parents=True)
        for filename in challenges.PAIR_FILES:
            (tmp_path / "LeanPool" / name / filename).touch()
    validated: list[dict[str, list[str]]] = []
    monkeypatch.setattr(challenges, "load_document", lambda path: {"projects": cards})
    monkeypatch.setattr(
        challenges,
        "check_pairs",
        lambda root, projects: validated.append(projects) or ([], 0),
    )
    arguments = ["challenges", "--repo", str(tmp_path), "--units", "B"]
    monkeypatch.setattr(sys, "argv", arguments)
    assert challenges.main() == 0
    assert validated == [{"B": ["B.main"]}]
    (tmp_path / "LeanPool/A/Submission.lean").unlink()
    assert challenges.main() == 1
    assert len(validated) == 1


def test_challenge_only_is_outside_verified_library(tmp_path: Path) -> None:
    """Leave submissions and unrelated modules in the standard validation units."""
    project = tmp_path / "LeanPool" / "Example"
    project.mkdir(parents=True)
    for filename in ["Challenge.lean", "Submission.lean", "Main.lean"]:
        (project / filename).touch()
    expected = ["LeanPool.Example.Main", "LeanPool.Example.Submission"]
    assert project_modules(tmp_path) == {"Example": expected}
    assert pool_units(tmp_path) == [expected]


def test_only_top_level_challenge_allows_sorry(tmp_path: Path) -> None:
    """Keep the unproved-term and unchecked-declaration bans everywhere else."""
    project = tmp_path / "LeanPool" / "Example"
    (project / "Nested").mkdir(parents=True)
    for relative in ["Submission.lean", "Nested/Challenge.lean"]:
        path = project / relative
        path.write_text("theorem demo : True := sorry\n")
        assert _forbidden(tmp_path, path) == ["sorry is forbidden"]
    path = project / "Challenge.lean"
    path.write_text("theorem demo : True := sorry\n")
    assert not _forbidden(tmp_path, path)
    path.write_text("theorem demo : True := by admit\n")
    assert _forbidden(tmp_path, path) == ["admit is forbidden"]
