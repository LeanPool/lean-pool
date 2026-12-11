"""Test the counting and issue rendering used by the weekly leaderboard."""

from datetime import UTC, datetime

import pytest

from lean_pool.leaderboard import count_credits, render_issue, standings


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
