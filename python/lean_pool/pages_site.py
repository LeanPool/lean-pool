"""Measure the assembled documentation site as GitHub Pages will.

Pages refuses a site over its limit only after the upload, and does not say how
large it is.
"""

from __future__ import annotations

import argparse
import os
from collections import Counter
from collections.abc import Iterator
from pathlib import Path

# Pages limits the tar file a site is uploaded in to "10GB" and does not say which
# gigabyte. The deploy-pages action counts its own "1 GB" as 1073741824 bytes
# (src/internal/deployment.js at cd2ce8fc), so this is the larger reading. It stops no
# site that Pages would take, and the warning starts below the smaller one.
LIMIT_BYTES = 10 * 1024**3
WARNING_SHARE = 0.9
TAR_BLOCK_BYTES = 512
TAR_RECORD_BYTES = 20 * TAR_BLOCK_BYTES
TAR_NAME_BYTES = 100
NAMED_PROJECTS = 5


def site_members(site: Path) -> Iterator[tuple[str, int]]:
    """Yield the name and size in bytes of everything `tar` stores for a site."""
    yield "./", 0
    pending = [site]
    while pending:
        with os.scandir(pending.pop()) as entries:
            for entry in entries:
                name = "./" + os.path.relpath(entry.path, site)
                if entry.is_dir():
                    pending.append(Path(entry.path))
                    yield name + "/", 0
                else:
                    yield name, entry.stat().st_size


def stored_bytes(name: str, size: int) -> int:
    """Return what `tar` writes for one member: its headers and its padded content."""
    blocks = 1 + -(-size // TAR_BLOCK_BYTES)
    length = len(name.encode())
    if length > TAR_NAME_BYTES:
        blocks += 1 + -(-(length + 1) // TAR_BLOCK_BYTES)
    return blocks * TAR_BLOCK_BYTES


def project_of(name: str) -> str | None:
    """Return the project a file of the site belongs to, if it belongs to one."""
    match name.split("/")[1:]:
        case ["LeanPool", project, *_] | ["exposition", "p", project, *_]:
            pass
        case ["exposition", "data", "projects", project]:
            pass
        case _:
            return None
    # A project is a module name, so what follows a dot is the file's extension.
    return project.partition(".")[0]


def size_report(total: int, projects: Counter[str]) -> str:
    """Say how large a site is, what the limit is and which projects are largest."""
    largest = ", ".join(
        f"{project} {size / 1e9:.2f} GB"
        for project, size in projects.most_common(NAMED_PROJECTS)
    )
    return (
        f"The documentation site is {total / 1e9:.2f} GB ({total / 1024**3:.2f} GiB) "
        f"as a tar file, {total / LIMIT_BYTES:.0%} of the {LIMIT_BYTES / 1e9:.2f} GB "
        f"({LIMIT_BYTES / 1024**3:.0f} GiB) GitHub Pages accepts. "
        f"Largest projects: {largest}."
    )


def check_size(site: Path) -> bool:
    """Report a site's size and return whether GitHub Pages can accept it."""
    total = 0
    projects: Counter[str] = Counter()
    for name, size in site_members(site):
        stored = stored_bytes(name, size)
        total += stored
        if project := project_of(name):
            projects[project] += stored
    # The archive ends with two empty blocks and fills its last record.
    total += 2 * TAR_BLOCK_BYTES
    total += -total % TAR_RECORD_BYTES
    report = size_report(total, projects)
    if total > LIMIT_BYTES:
        print(f"::error title=Documentation site too large::{report}")
    elif total > WARNING_SHARE * LIMIT_BYTES:
        print(f"::warning title=Documentation site near its limit::{report}")
    else:
        print(report)
    return total <= LIMIT_BYTES


def main() -> None:
    """Fail if GitHub Pages would refuse the site."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=Path, required=True)
    if not check_size(parser.parse_args().site):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
