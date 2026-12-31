"""Read what the generator writes with the exposition's own scripts."""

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

ASSETS = generate.DEFAULT_STATIC_DIRECTORY / "assets"
# Runs a page's script without a browser. Any property of the stand-in document
# is another stand-in, except what the script assigns; `fetch` resolves addresses
# against the page as a browser does. Prints what `outcome` returns once it does.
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
const created = [];
globalThis.document = standIn({
  createElement: () => { created.push(standIn()); return created.at(-1); },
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
const wait = setInterval(() => {
  const result = outcome();
  if (result === undefined) return;
  clearInterval(wait);
  // A page's redraw timer would keep the process alive.
  process.stdout.write(JSON.stringify(result), () => process.exit());
}, 5);
"""
GRAPH = """
const outcome = () => {
  const message = elements["graph-message"];
  if (message.hidden === false && message.textContent === "Loading…") return;
  return {
    title: elements["project-title"].textContent,
    message: message.hidden ? null : message.textContent,
  };
};
"""
# A row's cells are created before the next row's.
VIEWER = """
const outcome = () => {
  const { declCount: count, loadError: error } = elements;
  if (error.hidden === false) return { error: error.textContent };
  if (count.textContent === "") return;
  const links = created.filter((element) => element.className === "vcell-name");
  return {
    count: count.textContent,
    rows: links.map((link) => [link.textContent, link.href]),
  };
};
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
# Prints what the minimal file of every declaration of a project depends on.
CONES = """
const { coneIds } = require(process.argv[1]);
const project = JSON.parse(require("fs").readFileSync(0, "utf8"));
console.log(JSON.stringify(project.decls.map((_, id) => coneIds(project, id))));
"""
needs_node = pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")


@pytest.fixture
def address(tmp_path: Path) -> Iterator[str]:
    """Serve the test's directory as GitHub Pages does: `.gz` files as they are."""
    handler = functools.partial(SimpleHTTPRequestHandler, directory=tmp_path)
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        yield f"http://127.0.0.1:{server.server_port}/p/Demo/index.html"
        server.shutdown()


def load(address: str, script: str = "graph.js", outcome: str = GRAPH) -> dict:
    """Run a page's script at an address; return what `outcome` reports."""
    result = subprocess.run(
        ["node", "-e", outcome + PAGE, str(ASSETS / script), address, "Demo"],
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


def dependency_cones(nodes: list[dict], commands: list[dict]) -> list[dict]:
    """Return what the builder follows from each declaration of a project."""
    module = {"imports": [], "uses": [], "commands": commands}
    project = {"modules": ["LeanPool.Demo"], "moduleData": [module], "decls": nodes}
    result = subprocess.run(
        ["node", "-e", CONES, str(ASSETS / "minimal.js")],
        input=json.dumps(project),
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(result.stdout)


@needs_node
def test_only_references_the_builder_ignores_are_left_out() -> None:
    """A command keeps `sd` exactly if the builder emits one of its bodies."""
    commands = {
        ("base",): ("def", False),
        ("proof",): ("theorem", True),
        ("helper",): ("lemma", False),
        ("body",): ("def", True),
        ("name",): ("theorem", True),
        ("both", "fact"): ("def", True),
        ("facts", "more"): ("theorem", True),
    }
    names = [name for command in commands for name in command]
    nodes = [
        {"name": name, "kind": kind, "module": 0, "deps": []}
        for command, (kind, _) in commands.items()
        for name in command
    ]
    nodes[names.index("name")]["alias"] = True
    nodes[names.index("fact")]["kind"] = "theorem"
    entries = [
        {"t": "d", "s": 0, "e": 1, "n": list(command)}
        | ({"sd": ["base", "helper"]} if mentions else {})
        for command, (_, mentions) in commands.items()
    ]
    ids = {name: index for index, name in enumerate(names)}
    written = generate._remap_command_entries(entries, ids, nodes)
    assert [names[entry["d"][0]] for entry in written if "sd" in entry] == [
        "body",
        "name",
        "both",
    ]
    everywhere = [
        entry | ({"sd": [ids["base"], ids["helper"]]} if "sd" in source else {})
        for entry, source in zip(written, entries, strict=True)
    ]
    cones = dependency_cones(nodes, written)
    assert cones == dependency_cones(nodes, everywhere)
    # The comparison sees references that matter.
    assert len(cones[ids["body"]]["ids"]) == 3
    assert len(cones[ids["proof"]]["ids"]) == 1


# Prints how many declarations the minimal file of the last one contains, and it.
BUILD = """
const { build } = require(process.argv[1]);
const { project, source } = JSON.parse(require("fs").readFileSync(0, "utf8"));
const result = build(project, [Buffer.from(source)], project.decls.length - 1);
console.log(JSON.stringify([result.declarationCount, result.text]));
"""


def positioned(source: str, commands: list[tuple[str, dict]]) -> list[dict]:
    """Give each command the place in ``source`` of the text it stands for."""
    entries, end = [], 0
    for text, entry in commands:
        start = source.index(text, end)
        end = start + len(text)
        binder = {"b": [[start + 9, end, ["Point", "Demo.Line", "Line"]]]}
        entries.append(
            {"s": start, "e": end} | entry | (binder if entry.get("k") == "var" else {})
        )
    return entries


@needs_node
def test_binder_pulls_in_what_an_open_namespace_names() -> None:
    """A short name counts in each namespace entered so far, and in no other."""
    lines = [
        ("namespace Demo", {"t": "c", "k": "ns", "ns": "Demo", "q": "Demo"}),
        ("def Point := Nat", {"t": "d", "d": [0]}),
        ("def Line := Nat", {"t": "d", "d": [1]}),
        ("def Other.Point := Nat", {"t": "d", "d": [2]}),
        ("variable (p : Point × Demo.Line)", {"t": "c", "k": "var"}),
        ("theorem goal : True := trivial", {"t": "d", "d": [3]}),
        ("end Demo", {"t": "c", "k": "end", "ns": "Demo"}),
    ]
    source = "\n".join(text for text, _ in lines) + "\n"
    names = ["Demo.Point", "Demo.Line", "Demo.Other.Point", "Demo.goal"]
    commands = positioned(source, lines)
    module = {"imports": ["Mathlib"], "uses": [], "commands": commands}
    project = {
        "project": "Demo",
        "modules": ["LeanPool.Demo"],
        "moduleData": [module],
        "decls": [
            {"name": name, "kind": kind, "module": 0, "deps": []}
            for name, kind in zip(names, ["def"] * 3 + ["theorem"], strict=True)
        ],
    }
    result = subprocess.run(
        ["node", "-e", BUILD, str(ASSETS / "minimal.js")],
        input=json.dumps({"project": project, "source": source}),
        capture_output=True,
        text=True,
        check=True,
    )
    count, text = json.loads(result.stdout)
    assert count == 3
    assert "def Point" in text and "def Line" in text
    assert "Other.Point" not in text


def write_declarations(site: Path, count: int) -> list[list[str]]:
    """Write an index as the generator does; return the rows a reader should see."""
    names = {"Alpha": [], "Beta": []}
    for number in range(count):
        names["Alpha" if number % 3 else "Beta"].append(f"ℝ.d{number:02d}")
    rows = {
        slug: [
            [name, "theorem", index, 0, 0, 0, 0, 0] for index, name in enumerate(own)
        ]
        for slug, own in names.items()
    }
    index = {
        "commit": "a" * 40,
        "totals": {"kinds": {"theorem": count}},
        "projects": [{"slug": slug} for slug in names],
    }
    payload = generate.build_declaration_index(rows, index)
    generate.write_declaration_index(site, payload)
    links = [
        [name, f"../p/{slug}/index.html#d{index}"]
        for slug, own in names.items()
        for index, name in enumerate(own)
    ]
    return sorted(links)


@needs_node
@pytest.mark.parametrize("count", [3, 20])
def test_viewer_joins_the_parts_of_the_index(
    tmp_path: Path, address: str, count: int
) -> None:
    """Every row is listed once, linked to its project, even if parts are empty."""
    rows = write_declarations(tmp_path, count)
    parts = sorted((tmp_path / "data").iterdir())
    assert len(parts) == generate.DECLARATION_PARTS
    shares = [len(json.loads(gzip.decompress(p.read_bytes()))["decls"]) for p in parts]
    assert sum(shares) == count
    assert max(shares) - min(shares) <= 1
    page = load(address.replace("p/Demo", "decls"), "viewer.js", VIEWER)
    assert page["count"] == f"{count} of {count} declarations"
    assert sorted(page["rows"]) == rows


@needs_node
def test_viewer_never_shows_a_part_of_the_index_as_all_of_it(
    tmp_path: Path, address: str
) -> None:
    """A missing part, and one of another deployment, leave a message."""
    write_declarations(tmp_path, 20)
    address = address.replace("p/Demo", "decls")
    path = tmp_path / "data/decls-5.json.gz"
    part = json.loads(gzip.decompress(path.read_bytes()))
    generate._write_json(path, part | {"commit": "b" * 40})
    assert "the site is being updated" in load(address, "viewer.js", VIEWER)["error"]
    path.unlink()
    error = load(address, "viewer.js", VIEWER)["error"]
    assert "HTTP 404 for data/decls-5.json.gz" in error


def test_index_part_too_long_for_a_browser_is_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The error says what to raise before Chrome fails to read the page."""
    monkeypatch.setattr(generate, "MAXIMUM_PART_CHARACTERS", 150)
    with pytest.raises(ValueError, match="raise DECLARATION_PARTS"):
        write_declarations(tmp_path, 20)
