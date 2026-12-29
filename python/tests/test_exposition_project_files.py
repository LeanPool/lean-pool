"""Write compressed project files and read them with the page's own script."""

from __future__ import annotations

import functools
import gzip
import json
import shutil
import subprocess
import threading
from collections.abc import Iterator
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest

from lean_pool.exposition import generate

SCRIPT = generate.DEFAULT_STATIC_DIRECTORY / "assets" / "graph.js"
# Runs the page's script without a browser. Any property of the stand-in document
# is another stand-in, except what the script assigns; `fetch` resolves addresses
# against the page as a browser does. Prints the title and message it leaves.
PAGE = """
const fs = require("fs");
const [script, page, slug] = process.argv.slice(1);
const standIn = (own = {}) => new Proxy(function () {}, {
  get: (_, key) => {
    if (key === Symbol.toPrimitive) return () => 0;
    if (key === Symbol.iterator) return [][Symbol.iterator].bind([]);
    if (!(key in own)) own[key] = standIn();
    return own[key];
  },
  set: (_, key, value) => { own[key] = value; return true; },
  apply: () => standIn(),
});
const elements = {};
globalThis.document = standIn({
  getElementById: (id) => (elements[id] ??= standIn({ textContent: "" })),
  body: { dataset: { slug } },
});
globalThis.window = globalThis;
globalThis.location = { hash: "" };
globalThis.getComputedStyle = () => ({ getPropertyValue: () => "#000000" });
for (const name of ["addEventListener", "requestAnimationFrame", "matchMedia",
  "ResizeObserver"]) globalThis[name] = standIn();
const download = globalThis.fetch;
globalThis.fetch = (address) => download(new URL(address, page));
(0, eval)(fs.readFileSync(script, "utf8"));
const message = elements["graph-message"];
const wait = setInterval(() => {
  if (message.hidden === false && message.textContent === "Loading…") return;
  clearInterval(wait);
  const result = JSON.stringify({
    title: elements["project-title"].textContent,
    message: message.hidden ? null : message.textContent,
  });
  // The page's redraw timer would keep the process alive.
  process.stdout.write(result, () => process.exit());
}, 5);
"""
PROJECT = {
    "project": "Demo",
    "title": "Démo ℝ ≤ 𝕜",
    "stats": {"nodes": 1, "edges": 0, "kinds": {"theorem": 1}},
    "modules": ["LeanPool.Demo"],
    "layers": [1],
    "decls": [
        {
            "name": "Demo.a",
            "kind": "theorem",
            "module": 0,
            "layer": 0,
            "order": 0,
            "deps": [],
        }
    ],
}
needs_node = pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")


@pytest.fixture
def address(tmp_path: Path) -> Iterator[str]:
    """Serve the test's directory as GitHub Pages does: `.gz` files as they are."""
    handler = functools.partial(SimpleHTTPRequestHandler, directory=tmp_path)
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        yield f"http://127.0.0.1:{server.server_port}/p/Demo/index.html"
        server.shutdown()


def load(address: str) -> dict:
    """Run the page's script at an address; return its title and message."""
    result = subprocess.run(
        ["node", "-e", PAGE, str(SCRIPT), address, "Demo"],
        capture_output=True,
        text=True,
        check=True,
        timeout=20,
    )
    return json.loads(result.stdout)


def write_project(site: Path) -> Path:
    """Write the example project's file as the generator does."""
    path = site / "data/projects/Demo.json.gz"
    generate._write_json(path, PROJECT)
    return path


def test_equal_projects_are_equal_files(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The gzip header holds neither a time nor a name."""
    first = write_project(tmp_path / "first").read_bytes()
    monkeypatch.setattr("time.time", lambda: 1e9)
    path = tmp_path / "Other.json.gz"
    generate._write_json(path, PROJECT)
    assert path.read_bytes() == first
    flags, modified = first[3], first[4:8]
    assert (flags, modified) == (0, bytes(4))
    assert json.loads(gzip.decompress(first)) == PROJECT


@needs_node
def test_page_reads_the_compressed_project_file(tmp_path: Path, address: str) -> None:
    """The page's script decompresses and draws what the generator wrote."""
    write_project(tmp_path)
    assert load(address) == {"title": PROJECT["title"], "message": None}


@needs_node
def test_page_names_the_project_file_it_could_not_load(
    tmp_path: Path, address: str
) -> None:
    """A missing file and one that is not compressed both leave a message."""
    message = load(address)["message"]
    assert "data/projects/Demo.json.gz failed to load (HTTP 404)" in message
    path = tmp_path / "data/projects/Demo.json.gz"
    path.parent.mkdir(parents=True)
    path.write_text("{}")
    assert "data/projects/Demo.json.gz failed to load (" in load(address)["message"]
