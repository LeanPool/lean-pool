"""Test the counting and issue rendering used by the weekly leaderboard."""

from datetime import UTC, datetime
from pathlib import Path

import pytest

from lean_pool.leaderboard import (
    GITHUB_PROFILES,
    count_credits,
    load_github_profiles,
    render_issue,
    standings,
)


def test_count_credits() -> None:
    """Give coauthors full credit and count a person at most once per card."""
    projects = [
        {
            "authors": [" Martin Dvorak ", "Casey", "OpenAI", "Research contributors"],
            "contributors": ["Martin Dvořák", "casey", "Taylor"],
            "source": {"authors": ["Paper Author"]},
        },
        {"authors": ["Martin Dvořák", "Taylor", "Claude Opus 5.5", "Anthropic"]},
        {"authors": ["Casey", "Robin"], "contributors": []},
    ]
    assert standings(count_credits(projects)) == [
        (1, "Casey", 2),
        (1, "Martin Dvořák", 2),
        (1, "Taylor", 2),
        (4, "Robin", 1),
    ]


@pytest.mark.parametrize(
    "contributors", [None, "Robin", {"name": "Robin"}, ["Robin", 1]]
)
def test_malformed_contributor_credits(
    contributors: object, caplog: pytest.LogCaptureFixture
) -> None:
    """Keep valid credits from the same card and the rest of the registry."""
    projects = [
        {"slug": "old-project", "authors": ["Casey"], "contributors": contributors},
        {"authors": ["Casey"], "contributors": ["Taylor"]},
    ]
    assert standings(count_credits(projects)) == [(1, "Casey", 2), (2, "Taylor", 1)]
    assert "Project old-project has malformed contributors." in caplog.text


def test_render_issue() -> None:
    """Keep ties at the cutoff visible and escape names in both tables."""
    projects = [
        {"authors": [f"Author | {number}" for number in range(11)]},
        {"authors": ["@Robin", "<Casey>"]},
        {"authors": [f"Author | {number}" for number in range(11)]},
    ]
    issue = render_issue(
        projects,
        "https://example.org/cards",
        datetime(2026, 12, 11, tzinfo=UTC),
        {"Author | 0": "author-zero", "<Casey>": "casey", "@Robin": "bad/path"},
    )
    leaders, remaining = issue.split("<details>")
    assert "| Rank | Author | Projects | Relative to the leader |" in leaders
    assert leaders.count("🥇 1 |") == 11
    assert r"[Author \| 0](https://github.com/author-zero)" in leaders
    assert "Updated **2026-12-11 UTC**" in leaders
    assert "<summary>See 2 more authors</summary>" in remaining
    assert "<span>@</span>Robin" in remaining
    assert r"[\<Casey\>](https://github.com/casey)" in remaining
    assert "bad/path" not in remaining
    assert "https://example.org/cards" in remaining
    assert "Each person credited individually as an author or contributor" in remaining


@pytest.mark.parametrize("names", [("Casey", "casey"), ("casey", "Casey")])
def test_github_profile_matches_either_credit_order(names: tuple[str, str]) -> None:
    """Preserve the link while displaying the first spelling found."""
    issue = render_issue(
        [{"authors": [name]} for name in names],
        "https://example.org/cards",
        datetime(2026, 12, 11, tzinfo=UTC),
        {"CASEY": "casey"},
    )
    assert f"[{names[0]}](https://github.com/casey)" in issue
    assert issue.count("https://github.com/casey") == 1


def test_conflicting_github_profiles(caplog: pytest.LogCaptureFixture) -> None:
    """Leave the credit unlinked when its spellings point to different people."""
    issue = render_issue(
        [{"authors": ["Martin Dvořák"]}],
        "https://example.org/cards",
        datetime(2026, 12, 11, tzinfo=UTC),
        {"Martin Dvorak": "first-login", "Martin Dvořák": "second-login"},
    )
    assert "**Martin Dvořák**" in issue
    assert "https://github.com/" not in issue
    assert "Conflicting GitHub logins" in caplog.text


def test_checked_in_github_profiles(caplog: pytest.LogCaptureFixture) -> None:
    """Validate the data shipped with the renderer through its CLI loader."""
    profiles = load_github_profiles(GITHUB_PROFILES)
    assert profiles
    assert not caplog.records


def test_load_github_profiles_skips_bad_logins(
    tmp_path: Path, caplog: pytest.LogCaptureFixture
) -> None:
    """Keep valid links when individual login values are malformed."""
    path = tmp_path / "profiles.json"
    path.write_text(
        '{"Casey": "casey", "Robin": 123, "Taylor": "bad/path", "Avery": null}',
        encoding="utf-8",
    )
    assert load_github_profiles(path) == {"Casey": "casey"}
    for name in ("Robin", "Taylor", "Avery"):
        assert f"Invalid GitHub login for {name!r}" in caplog.text


@pytest.mark.parametrize("document", ["null", "[]", '"casey"', "{"])
def test_load_github_profiles_skips_invalid_documents(
    document: str, tmp_path: Path, caplog: pytest.LogCaptureFixture
) -> None:
    """Allow standings to render if the optional profile document is malformed."""
    path = tmp_path / "profiles.json"
    path.write_text(document, encoding="utf-8")
    assert load_github_profiles(path) == {}
    assert str(path) in caplog.text
