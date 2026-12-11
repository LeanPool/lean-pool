"""Render the GitHub issue that ranks Lean Pool's credited project authors.

Add a login to leaderboard_github.json when upstream attribution or a
public profile identifies the credited person's account.
"""

from __future__ import annotations

import argparse
import json
import logging
import re
from collections import Counter
from datetime import UTC, datetime
from itertools import groupby
from pathlib import Path
from unicodedata import normalize

from lean_pool.formalization import AI_CREDIT
from lean_pool.registry import LEGACY, load_document

LOGGER = logging.getLogger(__name__)
MARKER = "<!-- lean-pool-leaderboard -->"
GITHUB_PROFILES = Path(__file__).with_name("leaderboard_github.json")
GITHUB_LOGIN = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?")
COLLECTIVE_CREDIT = re.compile(r"\b(?:authors|contributors|team)$", re.IGNORECASE)
ORGANIZATIONS = {
    "alpha squared labs",
    "anthropic",
    "catskills research company",
    "frenzymath",
    "google deepmind",
    "math inc.",
    "math_xmum",
    "the flt project",
}
NAME_ALIASES = {
    "antoine de saint-germain": "Antoine de Saint Germain",
    "arthur f. ramos": "Arthur Freitas Ramos",
    "boon suan ho": "Ho Boon Suan",
    "david hulak": "David Barros Hulak",
    "martin dvorak": "Martin Dvořák",
    "ruy de queiroz": "Ruy J. G. B. de Queiroz",
    "yael dillies": "Yaël Dillies",
}
MEDALS = {1: "🥇", 2: "🥈", 3: "🥉"}


def _contributor_credits(card: dict) -> list[str]:
    """Read the optional contributor list while preserving authors on legacy cards."""
    contributors = card.get("contributors", [])
    if isinstance(contributors, list) and all(
        isinstance(credit, str) for credit in contributors
    ):
        return contributors
    LOGGER.warning(
        "Project %s has malformed contributors. Expected a list of strings.",
        card.get("slug", "<unknown>"),
    )
    return []


def _credit_name(credit: str) -> str:
    """Use one display name for equivalent registry spellings."""
    name = normalize("NFC", " ".join(credit.split()))
    return NAME_ALIASES.get(name.casefold(), name)


def count_credits(projects: list[dict]) -> Counter[str]:
    """Count each person credited individually once per project card."""
    names: dict[str, str] = {}
    counts: Counter[str] = Counter()
    for card in projects:
        credits = set()
        for credit in card["authors"] + _contributor_credits(card):
            name = _credit_name(credit)
            key = name.casefold()
            if (
                not name
                or key in ORGANIZATIONS
                or AI_CREDIT.fullmatch(name)
                or COLLECTIVE_CREDIT.search(name)
            ):
                continue
            names.setdefault(key, name)
            credits.add(key)
        counts.update(credits)
    return Counter({names[key]: count for key, count in counts.items()})


def standings(counts: Counter[str]) -> list[tuple[int, str, int]]:
    """Order by project count, sharing ranks across ties."""
    ordered = sorted(counts.items(), key=lambda entry: (-entry[1], entry[0].casefold()))
    rows = []
    for count, group in groupby(ordered, key=lambda entry: entry[1]):
        rank = len(rows) + 1
        rows.extend((rank, name, count) for name, _ in group)
    return rows


def load_github_profiles(path: Path) -> dict[str, str]:
    """Read optional profile links and skip malformed records with a warning."""
    try:
        document = json.loads(path.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, UnicodeDecodeError) as error:
        LOGGER.warning("Invalid GitHub profile JSON in %s: %s", path, error)
        return {}
    if not isinstance(document, dict):
        LOGGER.warning("GitHub profile file %s must contain a JSON object.", path)
        return {}
    profiles = {}
    for name, login in document.items():
        if isinstance(login, str) and GITHUB_LOGIN.fullmatch(login):
            profiles[name] = login
        else:
            LOGGER.warning("Invalid GitHub login for %r in %s.", name, path)
    return profiles


def _profile_logins_by_credit(profiles: dict[str, str]) -> dict[str, str | None]:
    """Index profiles as credits and omit links when valid logins disagree."""
    logins: dict[str, str | None] = {}
    for name, login in profiles.items():
        if not GITHUB_LOGIN.fullmatch(login):
            continue
        key = _credit_name(name).casefold()
        previous = logins.setdefault(key, login)
        if previous is not None and previous.casefold() != login.casefold():
            LOGGER.warning("Conflicting GitHub logins for %r.", name)
            logins[key] = None
    return logins


def markdown_name(name: str, github_login: str | None) -> str:
    """Render a registry credit with its verified GitHub link when available."""
    escaped = re.sub(r"([\\&<>\[\]`*_~|])", r"\\\1", name)
    label = escaped.replace("@", "<span>@</span>")
    if github_login and GITHUB_LOGIN.fullmatch(github_login):
        return f"[{label}](https://github.com/{github_login})"
    return label


def render_issue(
    projects: list[dict],
    registry_url: str,
    refreshed: datetime,
    github_profiles: dict[str, str],
) -> str:
    """Render the leaders and the expandable remainder of the standings."""
    rows = standings(count_credits(projects))
    lines = [
        MARKER,
        "## 🏆 Lean Pool Author Leaderboard",
        "",
        f"**{len(rows):,} people credited**"
        f" · **{len(projects):,} projects in the pool**",
        "",
        f"Updated **{refreshed:%Y-%m-%d} UTC** · Refreshes on Mondays",
    ]
    if rows:
        lines.extend(render_tables(rows, github_profiles))
    lines.extend(
        [
            "",
            "Each person credited individually as an author or contributor "
            "gets one point per project card. "
            "Equal scores share a rank. "
            f"[Project cards for this edition]({registry_url})",
        ]
    )
    return "\n".join(lines) + "\n"


def render_tables(
    rows: list[tuple[int, str, int]], github_profiles: dict[str, str]
) -> list[str]:
    """Draw bars for the leaders and a compact table for everyone else."""
    logins = _profile_logins_by_credit(github_profiles)
    table = ["| Rank | Author | Projects |", "|:---:|:---|---:|"]
    lines = [
        "",
        "### The leaders",
        "",
        table[0] + " Relative to the leader |",
        table[1] + " :--- |",
    ]
    remaining = []
    highest = rows[0][2]
    for rank, name, count in rows:
        author = markdown_name(name, logins.get(name.casefold()))
        if rank <= 10:
            medal = MEDALS.get(rank, "")
            filled = max(1, round(16 * count / highest))
            bar = "█" * filled + "░" * (16 - filled)
            lines.append(f"| {medal} {rank} | **{author}** | **{count}** | `{bar}` |")
        else:
            remaining.append(f"| {rank} | {author} | {count} |")
    if remaining:
        lines.extend(
            [
                "",
                "<details>",
                f"<summary>See {len(remaining):,} more authors</summary>",
                "",
                *table,
                *remaining,
                "",
                "</details>",
            ]
        )
    return lines


def main() -> None:
    """Print an issue body for the registry in the given checkout."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--registry-url", required=True)
    arguments = parser.parse_args()
    projects = load_document(arguments.repo / LEGACY)["projects"]
    profiles = load_github_profiles(GITHUB_PROFILES)
    print(
        render_issue(projects, arguments.registry_url, datetime.now(UTC), profiles),
        end="",
    )


if __name__ == "__main__":
    main()
