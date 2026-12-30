"""Check which documentation pages are compressed and that they still open."""

from __future__ import annotations

import functools
import gzip
import json
import logging
import re
import shutil
import subprocess
import tarfile
import threading
from collections.abc import Iterator
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest

from lean_pool import pages_site
from lean_pool.documentation_compression import compress_largest_pages, loading_page

HEAD = """\
<meta charset=UTF-8><link rel=stylesheet href=../../style.css>\
<title>LeanPool.Demo.«A &lt; ℝ»</title>\
<script defer=true src=../../mathjax-config.js></script>\
<script>const SITE_ROOT="../.././";</script>\
<script type=module src=../../search.js></script>"""
# Runs the script of the page at an address without a browser: the stand-ins record
# what it does to the document, and `fetch` resolves addresses as a browser does.
OPEN = """
const [page, visit, stored, input, early] = process.argv.slice(1);
const steps = [];
const html = await (await fetch(page)).text();
const elements = {
  "page-status": { textContent: html.match(/id="page-status">([^<]*)/)[1] },
  "compressed-page": {
    href: new URL(html.match(/id="compressed-page" href="([^"]*)"/)[1], page).href,
  },
};
const listeners = {};
const listen = (name, run) => { listeners[name] = run; };
globalThis.addEventListener = listen;
globalThis.location = {
  href: page,
  hash: new URL(page).hash,
  replace: (address) => steps.push(["fragment", address]),
};
globalThis.history = { scrollRestoration: "auto" };
globalThis.performance = { getEntriesByType: () => [{ type: visit }] };
globalThis.scrollY = 77;
// The page is short at first, and grows from one frame to the next.
let height = 1000;
const frames = [];
globalThis.requestAnimationFrame = (run) => frames.push(run);
globalThis.scrollTo = (_, position) => {
  scrollY = Math.min(position, height);
  steps.push(["scroll", scrollY]);
};
globalThis.sessionStorage = {
  getItem: (key) => {
    if (stored === "blocked") throw new Error("storage is blocked");
    return key.endsWith(page) && stored !== "" ? stored : null;
  },
  setItem: (key, position) => steps.push(["leave", key, position]),
};
let finish;
const finished = new Promise((resolve) => { finish = resolve; });
globalThis.document = {
  getElementById: (id) => elements[id],
  addEventListener: listen,
  querySelector: (selector) => ({
    scrollIntoView: () => steps.push(["scroll to", selector]),
  }),
  // The browser drops the listeners of the page before.
  open: () => { for (const name in listeners) delete listeners[name]; },
  write: (text) => steps.push(["write", text, history.scrollRestoration]),
  close: () => finish(),
};
const script = html.match(/<script>([^]*)<\\/script>/)[1];
(0, eval)(script);
const loading = elements["page-status"].textContent;
const failed = setInterval(() => {
  if (elements["page-status"].textContent !== loading) finish();
}, 5);
await finished;
clearInterval(failed);
const nextFrame = () => {
  height += 1000;
  for (const run of frames.splice(0)) run();
};
if (early) listeners[input]?.();
nextFrame();
listeners.DOMContentLoaded?.();
steps.push(["loaded"]);
listeners[input]?.();
listeners.load?.();
nextFrame();
listeners.pagehide?.();
process.stdout.write(JSON.stringify({
  loading, steps,
  status: elements["page-status"].textContent,
  restoration: history.scrollRestoration,
}));
"""
needs_node = pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")


def page_content(letters: int, head: str = HEAD) -> bytes:
    """Return a page that is about as large as the number of letters it shows."""
    text = "a" * letters
    return f"<html lang=en><head>{head}</head><body>ℝ {text}</body></html>".encode()


@pytest.fixture
def site(tmp_path: Path) -> Path:
    """Write module pages of several sizes, two of them equal, beside other files."""
    letters = {
        "LeanPool.html": 100,
        "LeanPool/Big.html": 90_000,
        "LeanPool/Demo/B.html": 60_000,
        "LeanPool/Demo/A.html": 60_000,
        "LeanPool/Demo/«C #1».html": 30_000,
        "LeanPool/Small.html": 700,
        "index.html": 200_000,
    }
    root = tmp_path / "site"
    for name, count in letters.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_bytes(page_content(count))
    (root / "search.js").write_text("x" * 100_000)
    return root


def tar_bytes(site: Path) -> int:
    """Return how much the site's members take in the tar file for Pages."""
    return sum(pages_site.stored_bytes(*item) for item in pages_site.site_members(site))


@pytest.mark.parametrize(
    ("excess", "expected"),
    [
        (0, []),
        (1, ["Big"]),
        (80_000, ["Big"]),
        (90_000, ["Big", "Demo/A"]),
        (150_000, ["Big", "Demo/A", "Demo/B"]),
        (210_000, ["Big", "Demo/A", "Demo/B", "Demo/«C #1»"]),
        # Not within reach: every page that gets smaller is compressed.
        (400_000, ["Big", "Demo/A", "Demo/B", "Demo/«C #1»"]),
    ],
)
def test_largest_pages_are_compressed_until_the_site_fits(
    site: Path, excess: int, expected: list[str]
) -> None:
    """The order is size, then path, and it stops at the first page that is enough."""
    target = tar_bytes(site) - excess
    before = {path: path.read_bytes() for path in site.rglob("*") if path.is_file()}
    compressed = compress_largest_pages(site, target, workers=2)
    assert compressed == [f"./LeanPool/{name}.html" for name in expected]
    assert (tar_bytes(site) <= target) is (excess != 400_000)
    for path, content in before.items():
        stored = path.with_name(path.name + ".gz")
        if f"./{path.relative_to(site)}" in compressed:
            assert gzip.decompress(stored.read_bytes()) == content
        else:
            assert path.read_bytes() == content
            assert not stored.exists()


def test_equal_sites_get_equal_files(site: Path, tmp_path: Path) -> None:
    """Neither the time nor the number of workers shows in the result."""
    copy = tmp_path / "copy"
    shutil.copytree(site, copy)
    target = tar_bytes(site) - 150_000
    first = compress_largest_pages(site, target, workers=1)
    assert compress_largest_pages(copy, target, workers=3) == first
    for path in site.rglob("*.*"):
        assert path.read_bytes() == (copy / path.relative_to(site)).read_bytes()
    # Rendering starts afresh, but a second pass would do no harm.
    assert compress_largest_pages(site, target, workers=1) == []


def test_size_check_counts_the_compressed_pages(
    site: Path, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The size before the upload is that of the files that are really there."""
    compress_largest_pages(site, 0, workers=1)
    archive = tmp_path / "artifact.tar"
    with tarfile.open(archive, "w", format=tarfile.GNU_FORMAT) as stream:
        stream.add(site, arcname=".")
        names = stream.getnames()
    assert "./LeanPool/Big.html.gz" in names
    closing = archive.stat().st_size - tar_bytes(site)
    assert 2 * 512 <= closing < 2 * 512 + 10_240
    assert pages_site.project_of("./LeanPool/Big.html.gz") == "Big"
    assert pages_site.project_of("./LeanPool/Demo/A.html.gz") == "Demo"
    assert pages_site.check_size(site)
    assert f"{archive.stat().st_size / 1e9:.2f} GB" in capsys.readouterr().out


def test_log_names_the_number_of_pages_and_the_smallest(
    site: Path, caplog: pytest.LogCaptureFixture
) -> None:
    """The log shows how close the documentation is to having only small pages left."""
    caplog.set_level(logging.INFO)
    compress_largest_pages(site, tar_bytes(site) - 150_000, workers=1)
    assert "Compressed 3 of 5 documentation pages" in caplog.text
    assert "the smallest of 60 KB" in caplog.text


def test_loading_page_keeps_the_head_without_the_scripts() -> None:
    """Title, style and address are there for readers without JavaScript."""
    text = loading_page("./LeanPool/Demo/«C #1».html", page_content(9)).decode()
    assert "<title>LeanPool.Demo.«A &lt; ℝ»</title>" in text
    assert "<link rel=stylesheet href=../../style.css>" in text
    assert text.count("<script") == 1
    assert "src=" not in text
    address = "%C2%ABC%20%231%C2%BB.html"
    assert f'<link rel="canonical" href="{address}">' in text
    assert f'<a id="compressed-page" href="{address}.gz">Download' in text
    assert "needs JavaScript" in text


def test_loading_page_keeps_a_description_and_a_canonical_address() -> None:
    """What a page says about itself stays, and its own canonical address wins."""
    own = '<meta name=description content="About ℝ"><link rel=canonical href=//x.org/a>'
    text = loading_page("LeanPool/A.html", page_content(9, HEAD + own)).decode()
    assert own in text
    assert text.count("canonical") == 1


def open_page(
    address: str,
    visit: str = "navigate",
    stored: str = "",
    action: str = "",
    early: bool = False,
) -> dict:
    """Run a loading page's script; return its steps and the message it leaves.

    Args:
        address: Where the page is opened.
        visit: How the reader got there, as the browser names it.
        stored: The position saved when the page was left before.
        action: The event of what the reader does while the page still loads.
        early: Whether they do it before the page is complete, too.
    """
    arguments = [address, visit, stored, action, "early" if early else ""]
    result = subprocess.run(
        ["node", "--input-type=module", "-e", OPEN, *arguments],
        capture_output=True,
        text=True,
        check=True,
        timeout=20,
    )
    return json.loads(result.stdout)


@pytest.fixture
def address(site: Path) -> Iterator[str]:
    """Serve the site, all compressed, as Pages does: `.gz` files as they are."""
    compress_largest_pages(site, 0, workers=1)
    handler = functools.partial(SimpleHTTPRequestHandler, directory=site)
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        yield f"http://127.0.0.1:{server.server_port}/LeanPool/Demo/"
        server.shutdown()


@needs_node
@pytest.mark.parametrize(
    "suffix", ["", "#Demo.f", "?jump=src#Demo.f", "?a=/x/&b=//x.org/y#/../../z"]
)
def test_page_is_written_from_the_file_beside_it(address: str, suffix: str) -> None:
    """Neither the query nor the fragment has a say in what is loaded."""
    page = address + "%C2%ABC%20%231%C2%BB.html" + suffix
    result = open_page(page)
    assert result["loading"] == "Loading…"
    write, *others = result["steps"]
    assert write == ["write", page_content(30_000).decode(), "manual"]
    fragment = re.sub(r"^[^#]*", "", suffix)
    assert others == [
        *([["fragment", fragment]] if fragment else []),
        ["loaded"],
        ["scroll to", ":target"],
        ["leave", f"scroll position of {page}", 77],
    ]
    assert result["restoration"] == "auto"


@needs_node
@pytest.mark.parametrize("visit", ["back_forward", "reload"])
@pytest.mark.parametrize(
    ("stored", "expected"),
    [("0", [0]), ("700", [700]), ("1234.5", [1000, 1234.5])],
)
def test_returning_reader_finds_their_position(
    address: str, visit: str, stored: str, expected: list[float]
) -> None:
    """Back and reload lead there as soon as the page is long enough, and it stays."""
    result = open_page(f"{address}A.html#Demo.f", visit, stored)
    scrolls = [["scroll", position] for position in expected]
    assert result["steps"][1:-1] == [*scrolls, ["loaded"], scrolls[-1]]
    assert result["steps"][-1][-1] == expected[-1]


@needs_node
def test_position_beyond_the_end_is_given_up_after_loading(address: str) -> None:
    """A page that became shorter opens at its end, and is not held there."""
    result = open_page(f"{address}A.html", "back_forward", "99999")
    assert result["steps"][-3:-1] == [["loaded"], ["scroll", 2000]]


@needs_node
@pytest.mark.parametrize(
    ("visit", "stored"),
    [("navigate", "1234"), ("back_forward", ""), ("back_forward", "blocked")],
)
def test_other_visits_lead_to_the_fragment(
    address: str, visit: str, stored: str
) -> None:
    """So does a link to a page read before, and a browser that stores nothing."""
    result = open_page(f"{address}A.html#Demo.f", visit, stored)
    target = [["fragment", "#Demo.f"], ["loaded"], ["scroll to", ":target"]]
    assert result["steps"][1:-1] == target


@needs_node
@pytest.mark.parametrize("action", ["wheel", "touchmove", "pointerdown", "keydown"])
@pytest.mark.parametrize("visit", ["navigate", "reload"])
@pytest.mark.parametrize("early", [False, True])
def test_reader_who_moves_on_is_not_moved_back(
    address: str, visit: str, action: str, early: bool
) -> None:
    """Once the reader scrolls, nothing that comes later changes their position."""
    result = open_page(f"{address}A.html#Demo.f", visit, "1234", action, early)
    names = [name for name, *_ in result["steps"]]
    before = ["scroll"] if visit == "reload" else []
    if not early:
        before = ["scroll", "scroll"] if visit == "reload" else ["fragment"]
    assert names == ["write", *before, "loaded", "leave"]
    assert result["restoration"] == "auto"


@needs_node
@pytest.mark.parametrize(
    ("damage", "message"),
    [("missing", "HTTP 404"), ("cut", ""), ("plain", "")],
)
def test_failed_download_leaves_a_message(
    address: str, site: Path, damage: str, message: str
) -> None:
    """The page says so, and still holds the link to the compressed file."""
    path = site / "LeanPool/Demo/A.html.gz"
    content = path.read_bytes()
    path.unlink()
    if damage != "missing":
        path.write_bytes(content[:-6] if damage == "cut" else page_content(9))
    result = open_page(f"{address}A.html")
    assert result["status"].startswith(f"This page could not be loaded ({message}")
    assert result["steps"] == [["loaded"]]
