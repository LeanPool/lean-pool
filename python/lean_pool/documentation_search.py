"""Publish doc-gen's search data in compressed parts.

doc-gen writes what its search box, instance lists and "imported by" lists read
into one JSON file, and its script turns that file into one string. Chrome allows
no string over 2^29 - 24 characters, which 2.4 million declarations exceed, and the
file counts in full towards the size limit of GitHub Pages. So the data is
published as a fixed number of gzip files, each a JSON object of the same shape
that holds a share of the entries, and doc-gen's script is changed to merge them.

The number is fixed so that the script needs no list of the parts, which could
belong to another deployment than they do.
"""

from __future__ import annotations

import argparse
import gzip
import json
import logging
import re
import time
from collections.abc import Iterator
from itertools import islice
from pathlib import Path

LOGGER = logging.getLogger(__name__)
SEARCH_DATA = "declarations/declaration-data.bmp"
PART_COUNT = 8
PARTS = tuple(
    f"declarations/declaration-data-{part}.json.gz" for part in range(PART_COUNT)
)
# Half of what Chrome and Node accept. Raise PART_COUNT when a part gets there.
MAXIMUM_PART_CHARACTERS = 2**28
GZIP_LEVEL = 6
LOADER = "declaration-data.js"
# What to replace in doc-gen's `getData`, and by what. The steps around it, which
# would cache the data in IndexedDB, stay as they are.
LOADER_CHANGES = (
    (
        """\
    const dataListUrl = new URL(
      `${SITE_ROOT}/declarations/declaration-data.bmp`,
      window.location
    );
""",
        f"""\
    const partUrls = Array.from({{ length: {PART_COUNT} }}, (_, part) => new URL(
      `${{SITE_ROOT}}/declarations/declaration-data-${{part}}.json.gz`,
      window.location
    ));
""",
    ),
    (
        """\
      const dataListRes = await fetch(dataListUrl);
      const data = await dataListRes.json();
""",
        """\
      const data = mergeParts(await Promise.all(partUrls.map(fetchPart)));
""",
    ),
)
LOADER_FUNCTIONS = """
/**
 * Fetch one part of the declaration data. Lean Pool splits it because one string
 * cannot hold all of it in Chrome. GitHub Pages sends a .gz file as it is.
 * @param {URL} url
 * @returns {Promise<Object>}
 */
async function fetchPart(url) {
  const response = await fetch(url);
  if (!response.ok) {
    throw new Error(`HTTP ${response.status} for ${url}`);
  }
  const json = response.body.pipeThrough(new DecompressionStream("gzip"));
  return await new Response(json).json();
}

/**
 * Join the parts, in order, to the object that was split.
 * @param {Array<Object>} parts
 * @returns {Object}
 */
function mergeParts(parts) {
  const data = {};
  for (const part of parts) {
    for (const [name, entries] of Object.entries(part)) {
      data[name] = Object.assign(data[name] ?? {}, entries);
    }
  }
  return data;
}
"""
# doc-gen wrote an end tag for the link up to Lean 4.36. Since 4.37 it renders
# through Lean's HTML printer, which closes the link in its start tag.
PREFETCH = re.compile(
    r'<link rel="(?:prefetch|preload)" href="[^"<>]*/'
    + re.escape(SEARCH_DATA)
    + r'" as="image"(?:></link>|/>)'
)
REFERENCE = re.compile(r"<[^<>]*" + re.escape(SEARCH_DATA))


def split_entries(data: dict[str, dict]) -> Iterator[dict[str, dict]]:
    """Yield the parts: each holds a run of the entries of every map in the data."""
    for part in range(PART_COUNT):
        yield {
            name: dict(
                islice(
                    entries.items(),
                    len(entries) * part // PART_COUNT,
                    len(entries) * (part + 1) // PART_COUNT,
                )
            )
            for name, entries in data.items()
        }


def write_parts(site: Path) -> tuple[int, int]:
    """Replace the search data by its parts.

    Returns:
        The size of the data before and after, in bytes.
    """
    source = site / SEARCH_DATA
    before, after = source.stat().st_size, 0
    data = json.loads(source.read_bytes())
    for name, part in zip(PARTS, split_entries(data), strict=True):
        text = json.dumps(part, separators=(",", ":"), ensure_ascii=False)
        if len(text) > MAXIMUM_PART_CHARACTERS:
            raise ValueError(
                f"{name} has {len(text)} characters, over {MAXIMUM_PART_CHARACTERS}: "
                "raise PART_COUNT in documentation_search.py"
            )
        content = gzip.compress(text.encode(), compresslevel=GZIP_LEVEL, mtime=0)
        (site / name).write_bytes(content)
        after += len(content)
    source.unlink()
    return before, after


def patch_loader(script: str) -> str:
    """Make doc-gen's script read the parts.

    Raises:
        ValueError: The script is not the one these changes were written for.
    """
    for old, new in LOADER_CHANGES:
        if (count := script.count(old)) != 1:
            raise ValueError(
                f"{LOADER} has {count} copies of the text to replace, not one. If "
                f"doc-gen changed, adapt documentation_search.py to it:\n{old}"
            )
        script = script.replace(old, new)
    return script + LOADER_FUNCTIONS


def remove_prefetch(page: str) -> str:
    """Drop the request for the search data from the head of a page.

    The page's own script asks for the data as soon as it runs.

    Raises:
        ValueError: The page refers to the search data in another way as well.
    """
    page = PREFETCH.sub("", page)
    if reference := REFERENCE.search(page):
        raise ValueError(f"unknown use of the search data: {reference[0]}")
    return page


def publish_search_data(site: Path) -> None:
    """Split a rendered site's search data and adapt what reads it.

    Module pages under `LeanPool/` are left to `compact_pages`, which rewrites them
    anyway.
    """
    started = time.monotonic()
    loader = site / LOADER
    loader.write_text(patch_loader(loader.read_text()))
    for path in (*site.glob("*.html"), *site.glob("find/*.html")):
        path.write_text(remove_prefetch(path.read_text()))
    before, after = write_parts(site)
    LOGGER.info(
        "Compressed the search data from %.2f GB to %.2f GB in %.0f seconds",
        before / 1e9,
        after / 1e9,
        time.monotonic() - started,
    )


def main() -> None:
    """Check that the changes fit a copy of doc-gen's script."""
    parser = argparse.ArgumentParser(description=main.__doc__)
    parser.add_argument("script", type=Path)
    try:
        patch_loader(parser.parse_args().script.read_text())
    except ValueError as error:
        message = str(error).replace("\n", "%0A")
        print(f"::error title=doc-gen changed its search script::{message}")
        raise SystemExit(1) from error


if __name__ == "__main__":
    main()
