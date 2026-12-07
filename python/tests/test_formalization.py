"""Check required metadata and lossless initialization."""

from pathlib import Path

import pytest
import yaml

from lean_pool.formalization import FILENAME, check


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
    assert (
        record["related_formalizations"][0]["id"] == "https://github.com/example/repo"
    )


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
