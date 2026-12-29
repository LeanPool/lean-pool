"""Prepare the assembled documentation site for GitHub Pages.

`shorten-exposition` leaves out of the exposition's project files the references
its pages never read. `check-size` measures the site as GitHub Pages will, before
the upload: Pages refuses a site over its limit without saying how large it is.
"""

from __future__ import annotations

import argparse
import gc
import json
import logging
import os
import time
from collections import Counter
from collections.abc import Iterator
from pathlib import Path

LOGGER = logging.getLogger(__name__)
# Pages limits the tar file a site is uploaded in to "10GB" and does not say which
# gigabyte. This is the larger reading, so no site that Pages would take is stopped
# here; the warning starts below the smaller one.
LIMIT_BYTES = 10 * 1024**3
WARNING_SHARE = 0.9
TAR_BLOCK_BYTES = 512
TAR_RECORD_BYTES = 20 * TAR_BLOCK_BYTES
TAR_NAME_BYTES = 100
NAMED_PROJECTS = 5
PROJECT_DATA = Path("exposition/data/projects")
# The kinds whose proof a minimal Lean file replaces by `sorry` (`PROOF_KINDS` in
# the exposition's `minimal.js`).
PROOF_KINDS = frozenset({"theorem", "lemma"})


def keeps_body(declaration: dict) -> bool:
    """Whether a minimal Lean file keeps this body (`bodyEmitted` in `minimal.js`)."""
    return declaration.get("alias") is True or declaration["kind"] not in PROOF_KINDS


def drop_unread_references(shard: dict) -> None:
    """Remove the references of one project that no exposition page can read.

    A command's `sd` lists what its source mentions. A minimal Lean file follows
    it only from a declaration whose body it keeps, after following all of that
    declaration's `deps`, so it is unread for a theorem and repeats `deps`
    otherwise. A theorem's `tdeps` defaults to its `deps`.
    """
    declarations = shard["decls"]
    for module in shard.get("moduleData", []):
        for command in module["commands"]:
            if "sd" not in command:
                continue
            readers = [
                set(declarations[index]["deps"])
                for index in command["d"]
                if keeps_body(declarations[index])
            ]
            if not readers:
                del command["sd"]
                continue
            followed = set.intersection(*readers)
            command["sd"] = [index for index in command["sd"] if index not in followed]
    for declaration in declarations:
        if declaration.get("tdeps") == declaration["deps"]:
            del declaration["tdeps"]


def shorten_project(path: Path) -> tuple[int, int]:
    """Rewrite one project file and return its size before and after, in bytes."""
    content = path.read_bytes()
    shard = json.loads(content)
    drop_unread_references(shard)
    short = json.dumps(shard, separators=(",", ":"), ensure_ascii=False).encode()
    if len(short) >= len(content):
        return len(content), len(content)
    path.write_bytes(short)
    return len(content), len(short)


def shorten_exposition(site: Path) -> tuple[int, int]:
    """Rewrite every project file of the exposition without its unread references.

    Projects are taken one at a time: parsing the largest one, 640 MB, needs 7 GB
    of memory.

    Returns:
        The size of all project files before and after, in bytes.
    """
    started = time.monotonic()
    paths = sorted((site / PROJECT_DATA).glob("*.json"))
    if not paths:
        raise ValueError(f"no project files in {site / PROJECT_DATA}")
    before = after = 0
    for path in paths:
        old, new = shorten_project(path)
        before += old
        after += new
    LOGGER.info(
        "Shortened %s exposition projects from %.2f GB to %.2f GB in %.0f seconds",
        len(paths),
        before / 1e9,
        after / 1e9,
        time.monotonic() - started,
    )
    return before, after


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
        case ["LeanPool", project]:
            return project.removesuffix(".html")
        case ["LeanPool", project, *_] | ["exposition", "p", project, *_]:
            return project
        case ["exposition", "data", "projects", project]:
            return project.removesuffix(".json")
    return None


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
    """Run one preparation step on an assembled site."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("shorten-exposition", "check-size"))
    parser.add_argument("--site", type=Path, required=True)
    arguments = parser.parse_args()
    logging.basicConfig(level=logging.INFO)
    if arguments.command == "shorten-exposition":
        # Project files are trees of millions of objects and hold no cycles.
        gc.disable()
        shorten_exposition(arguments.site)
    elif not check_size(arguments.site):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
