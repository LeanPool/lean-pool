"""Store the largest module pages compressed, as many as the site's size requires.

GitHub Pages limits a site's size, and compresses pages only while sending them. A
module page takes a fifteenth of its size as a gzip file, and a quarter of the bytes
are in the largest sixtieth of the pages. So the pages are compressed from the
largest down until the documentation has its target size, and all others stay what
they are.

`Module.html` then holds a small page that fetches `Module.html.gz` from beside it
and writes it into the document. The address stays, and so do its fragments, its
query and what doc-gen's scripts find. Without JavaScript, or if the download fails,
the page links to the compressed file.
"""

from __future__ import annotations

import gzip
import logging
import re
import time
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from pathlib import Path
from urllib.parse import quote

from lean_pool.documentation_search import GZIP_LEVEL
from lean_pool.pages_site import site_members, stored_bytes

LOGGER = logging.getLogger(__name__)
# The exposition adds to this, and Pages accepts 10 GB for both.
TARGET_BYTES = 7 * 10**9
PAGES_PER_TASK = 16
HEAD = re.compile(rb"<head>(.*?)</head>", re.S)
SCRIPT = re.compile(rb"<script\b[^>]*>[^<]*</script>")
CANONICAL = re.compile(rb"<link\b[^>]*\brel=[\"']?canonical\b")
# The script is a block, because what it declares outlives `document.open`, beside
# the declarations of the scripts in the page it writes.
LOADING_PAGE = """\
<!DOCTYPE html>
<html lang="en"><head>%(head)s</head>
<body>
<p id="page-status">This page is stored compressed. Showing it needs JavaScript.</p>
<p><a id="compressed-page" href="%(file)s">Download the compressed page</a></p>
<script>
{
  const status = document.getElementById("page-status");
  const file = document.getElementById("compressed-page").href;
  const positionKey = () => "scroll position of " + location.href;

  const fetchPage = async () => {
    const response = await fetch(file);
    if (!response.ok) throw new Error("HTTP " + response.status);
    const page = response.body.pipeThrough(new DecompressionStream("gzip"));
    return new Response(page).text();
  };

  // Where the reader left this page, if they return to it or reload it.
  const savedPosition = () => {
    const [visit] = performance.getEntriesByType("navigation");
    if (!["back_forward", "reload"].includes(visit?.type)) return null;
    try {
      const position = sessionStorage.getItem(positionKey());
      return position === null ? null : Number(position);
    } catch {
      return null; // The browser blocks storage.
    }
  };

  // Do what the browser does while it loads a page itself: go to the position or the
  // fragment, and stay there while fonts change the layout, until the reader moves.
  const followLoading = (position) => {
    let following = true;
    const stop = () => { following = false; };
    for (const input of ["wheel", "touchmove", "pointerdown", "keydown"]) {
      addEventListener(input, stop, { passive: true });
    }
    // The page grows for a while, and scripts of other sites can delay its events.
    const goBack = () => {
      if (!following) return;
      scrollTo(0, position);
      if (scrollY + 1 < position) requestAnimationFrame(goBack);
    };
    if (position !== null) goBack();
    document.addEventListener("DOMContentLoaded", () => {
      if (following && position === null && location.hash) {
        location.replace(location.hash);
      }
    });
    addEventListener("load", () => {
      history.scrollRestoration = "auto";
      if (position !== null) goBack();
      else if (following) document.querySelector(":target")?.scrollIntoView();
      stop();
    });
  };

  const showPage = (page) => {
    const position = savedPosition();
    // The browser would restore the position while the page is still short.
    history.scrollRestoration = "manual";
    document.open();
    document.write(page);
    // `document.open` removes listeners, so these come after it.
    followLoading(position);
    addEventListener("pagehide", () => {
      sessionStorage.setItem(positionKey(), scrollY);
    });
    document.close();
  };

  status.textContent = "Loading\\u2026";
  fetchPage().then(showPage, (error) => {
    status.textContent = "This page could not be loaded (" + error.message + ").";
  });
}
</script>
</body></html>
"""


def loading_page(name: str, content: bytes) -> bytes:
    """Return what stands at a page's address while its content is compressed.

    It keeps the page's head without the scripts: title, style, and a description or
    canonical address if there is one. By default the canonical address is its own.
    """
    address = quote(name.rpartition("/")[2])
    head = SCRIPT.sub(b"", HEAD.search(content)[1])
    if not CANONICAL.search(head):
        head += f'<link rel="canonical" href="{address}">'.encode()
    text = LOADING_PAGE % {"head": head.decode(), "file": f"{address}.gz"}
    return text.encode()


def compress_page(site: Path, name: str) -> tuple[bytes, bytes]:
    """Return a page's loading page and its compressed content."""
    content = (site / name).read_bytes()
    compressed = gzip.compress(content, compresslevel=GZIP_LEVEL, mtime=0)
    return loading_page(name, content), compressed


def compress_until(
    site: Path, sizes: dict[str, int], excess: int, workers: int | None
) -> tuple[list[str], int]:
    """Compress pages in the order given until they take `excess` bytes less.

    A page that would take no less space is left as it is.

    Returns:
        The pages compressed, and the number of bytes this saved.
    """
    compressed: list[str] = []
    saved = 0
    with ProcessPoolExecutor(workers) as pool:
        files = pool.map(partial(compress_page, site), sizes, chunksize=PAGES_PER_TASK)
        for (name, size), (loader, content) in zip(sizes.items(), files, strict=False):
            if saved >= excess:
                break
            after = stored_bytes(name, len(loader))
            after += stored_bytes(f"{name}.gz", len(content))
            if (gain := stored_bytes(name, size) - after) > 0:
                (site / f"{name}.gz").write_bytes(content)
                (site / name).write_bytes(loader)
                compressed.append(name)
                saved += gain
        pool.shutdown(cancel_futures=True)
    return compressed, saved


def compress_largest_pages(
    site: Path, target: int = TARGET_BYTES, workers: int | None = None
) -> list[str]:
    """Compress the largest module pages in place until the site has its target size.

    Pages of one size are taken in the order of their paths, so equal sites get equal
    files.

    Args:
        site: The rendered documentation, with shortened pages.
        target: The size in bytes the site may have in the tar file Pages takes.
        workers: Processes to use; by default one for each processor.

    Returns:
        The pages compressed, the largest first.
    """
    started = time.monotonic()
    members = dict(site_members(site))
    total = sum(stored_bytes(name, size) for name, size in members.items())
    pages = {
        name: size
        for name, size in sorted(members.items(), key=lambda item: (-item[1], item[0]))
        if name.startswith("./LeanPool/") and name.endswith(".html")
    }
    compressed: list[str] = []
    if total > target:
        compressed, saved = compress_until(site, pages, total - target, workers)
        total -= saved
    smallest = pages[compressed[-1]] if compressed else 0
    LOGGER.info(
        "Compressed %s of %s documentation pages in %.0f seconds, the smallest of "
        "%.0f KB. The documentation has %.2f GB, and its target is %.2f GB",
        len(compressed),
        len(pages),
        time.monotonic() - started,
        smallest / 1e3,
        total / 1e9,
        target / 1e9,
    )
    return compressed
