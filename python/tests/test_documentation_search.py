"""Check that the search data survives its split and doc-gen's script reads it."""

from __future__ import annotations

import functools
import gzip
import json
import os
import shutil
import subprocess
import threading
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest
import yaml

from lean_pool import documentation_search
from lean_pool.documentation_search import (
    LOADER,
    PART_COUNT,
    PARTS,
    SEARCH_DATA,
    patch_loader,
    publish_search_data,
    remove_prefetch,
)

REPOSITORY = Path(__file__).resolve().parents[2]
# The part of doc-gen's script that fetches the data, as pinned in `docbuild`.
SCRIPT = """\
export class DeclarationDataCenter {
  declarationData = null;

  static requestSingleton = null;

  constructor(declarationData) {
    this.declarationData = declarationData;
  }

  static async init() {
    if (DeclarationDataCenter.requestSingleton === null) {
      DeclarationDataCenter.requestSingleton = DeclarationDataCenter.getData();
    }
    return await DeclarationDataCenter.requestSingleton;
  }

  static async getData() {
    const dataListUrl = new URL(
      `${SITE_ROOT}/declarations/declaration-data.bmp`,
      window.location
    );

    // try to use cache first
    // const data = await fetchCachedDeclarationData().catch(_e => null);
    const data = null;
    if (data) {
      // if data is defined, use the cached one.
      return new DeclarationDataCenter(data);
    } else {
      // undefined. then fetch the data from the server.
      const dataListRes = await fetch(dataListUrl);
      const data = await dataListRes.json();
      // TODO https://github.com/leanprover/doc-gen4/issues/133
      // await cacheDeclarationData(data);
      return new DeclarationDataCenter(data);
    }
  }
}
"""
# Prints what the script of the site at an address has read, or why it could not.
READ = """
const [script, page] = process.argv.slice(1);
globalThis.window = { location: page };
globalThis.SITE_ROOT = "../.././";
const { DeclarationDataCenter } = await import(script);
try {
  const center = await DeclarationDataCenter.init();
  process.stdout.write(JSON.stringify(center.declarationData));
} catch (error) {
  process.stdout.write(String(error));
}
"""
LINK = '<link rel="{}" href=".//declarations/declaration-data.bmp" as="image"></link>'
# The same link as Lean's HTML printer writes it, which doc-gen uses since Lean 4.37.
SELF_CLOSED_LINK = LINK.replace("></link>", "/>")
PAGE = "<html><head>{}</head><body>x &lt; ℝ</body></html>"
needs_node = pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")


def search_data() -> str:
    """Return data like doc-gen's: more, fewer and as many entries as parts."""
    names = [*(f"Demo.«a {number}»" for number in range(50)), "ℝ.b", "7", "3"]
    data = {
        "declarations": {
            name: {"docLink": f"./LeanPool/Demo.html#{name}", "kind": "theorem"}
            for name in names
        },
        "instances": {"Add": ["Demo.instAdd"], "Mul": []},
        "instancesFor": {},
        "modules": {
            f"LeanPool.M{number}": {"importedBy": [], "url": f"./{number}.html"}
            for number in range(PART_COUNT)
        },
    }
    return json.dumps(data, separators=(",", ":"), ensure_ascii=False)


@pytest.fixture
def site(tmp_path: Path) -> Path:
    """Write the files of a rendered site that concern its search."""
    (tmp_path / LOADER).write_text(SCRIPT)
    (tmp_path / "find").mkdir()
    (tmp_path / "find/index.html").write_text(PAGE.format(LINK.format("preload")))
    for name in ("404", "index"):
        path = tmp_path / f"{name}.html"
        path.write_text(PAGE.format(LINK.format("prefetch")))
    (tmp_path / "declarations").mkdir()
    (tmp_path / SEARCH_DATA).write_text(search_data())
    return tmp_path


def read_in_script(site: Path) -> str:
    """Return what the site's own script reads when a module page runs it."""
    # Node takes the ending for the kind of script, where a page says it itself.
    script = shutil.copyfile(site / LOADER, site / "loader.mjs")
    handler = functools.partial(SimpleHTTPRequestHandler, directory=site)
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        page = f"http://127.0.0.1:{server.server_port}/LeanPool/Demo/A.html"
        command = ["node", "--input-type=module", "-e", READ, script.as_uri(), page]
        result = subprocess.run(
            command, capture_output=True, text=True, check=True, timeout=60
        )
        server.shutdown()
    return result.stdout


def test_parts_hold_every_entry_in_order(site: Path) -> None:
    """Each part is JSON of the same shape, and joining them gives the data back."""
    publish_search_data(site)
    parts = [json.loads(gzip.decompress((site / name).read_bytes())) for name in PARTS]
    data = json.loads(search_data())
    assert all(list(part) == list(data) for part in parts)
    for name, entries in data.items():
        joined = [entry for part in parts for entry in part[name].items()]
        assert joined == list(entries.items())
    assert not (site / SEARCH_DATA).exists()
    assert sorted((site / "declarations").iterdir()) == [site / name for name in PARTS]


@needs_node
def test_script_reads_the_same_data(site: Path) -> None:
    """The changed script ends up with what the original read, in the same order."""
    before = read_in_script(site)
    publish_search_data(site)
    assert read_in_script(site) == before
    assert json.loads(before) == json.loads(search_data())


@needs_node
def test_script_reports_a_missing_part(site: Path) -> None:
    """Search over some of the declarations must not pass for search over all."""
    publish_search_data(site)
    (site / PARTS[3]).unlink()
    assert read_in_script(site).startswith("Error: HTTP 404 for http://127.0.0.1:")


def test_equal_data_gives_equal_parts(site: Path) -> None:
    """The gzip header holds neither a time nor a name."""
    publish_search_data(site)
    first = [(site / name).read_bytes() for name in PARTS]
    (site / LOADER).write_text(SCRIPT)
    (site / SEARCH_DATA).write_text(search_data())
    publish_search_data(site)
    assert [(site / name).read_bytes() for name in PARTS] == first
    assert all(content[3:8] == bytes(5) for content in first)


def test_part_near_the_string_limit_is_refused(
    site: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The pool's growth must stop the publication before it stops the search."""
    monkeypatch.setattr(documentation_search, "MAXIMUM_PART_CHARACTERS", 100)
    with pytest.raises(ValueError, match="over 100: raise PART_COUNT"):
        publish_search_data(site)
    assert (site / SEARCH_DATA).exists()


def test_steps_around_the_download_stay() -> None:
    """Only the address and the download change, not the caching doc-gen prepares."""
    script = patch_loader(SCRIPT)
    assert "dataList" not in script
    assert SEARCH_DATA not in script
    for step in ("await fetchCachedDeclarationData()", "await cacheDeclarationData("):
        assert script.count(step) == 1
    for old, new in documentation_search.LOADER_CHANGES:
        script = script.replace(new, old)
    assert script == SCRIPT + documentation_search.LOADER_FUNCTIONS


@pytest.mark.parametrize("changed", ["fetch(dataListUrl)", "window.location\n"])
@pytest.mark.parametrize("copies", [0, 2])
def test_unknown_script_is_refused(site: Path, changed: str, copies: int) -> None:
    """A doc-gen update that rewrites the download stops the publication."""
    text = next(old for old, _ in documentation_search.LOADER_CHANGES if changed in old)
    (site / LOADER).write_text(SCRIPT.replace(text, text * copies))
    with pytest.raises(ValueError, match=f"has {copies} copies"):
        publish_search_data(site)
    assert (site / SEARCH_DATA).exists()


def test_no_page_asks_for_the_old_file(site: Path) -> None:
    """The link that fetched it early goes, and the rest of the page stays."""
    publish_search_data(site)
    for name in ("404.html", "index.html", "find/index.html"):
        assert (site / name).read_text() == PAGE.format("")


@pytest.mark.parametrize("link", [LINK, SELF_CLOSED_LINK])
@pytest.mark.parametrize("relation", ["prefetch", "preload"])
def test_the_link_goes_in_either_spelling(link: str, relation: str) -> None:
    """doc-gen wrote an end tag up to Lean 4.36 and closes the start tag since."""
    assert remove_prefetch(PAGE.format(link.format(relation))) == PAGE.format("")


def test_other_use_of_the_old_file_is_refused() -> None:
    """A page may name the file in its text but not use it in a way unknown here."""
    text = f"<p>{SEARCH_DATA}</p>"
    assert remove_prefetch(text) == text
    with pytest.raises(ValueError, match="unknown use of the search data: <img"):
        remove_prefetch(f'<img src="{SEARCH_DATA}">')


@pytest.mark.parametrize("known", [True, False])
def test_preflight_checks_the_pinned_script(tmp_path: Path, known: bool) -> None:
    """A doc-gen update that the changes do not fit fails in its pull request."""
    workflow = yaml.safe_load((REPOSITORY / ".github/workflows/docs.yml").read_text())
    steps = workflow["jobs"]["preflight"]["steps"]
    (step,) = [
        step for step in steps if step.get("name") == ("Check doc-gen's search script")
    ]
    script = SCRIPT if known else SCRIPT.replace("await fetch(", "await load(")
    (tmp_path / "script.js").write_text(script)
    # Stands in for the download: the last argument is the address.
    curl = tmp_path / "curl"
    curl.write_text(
        '#!/bin/sh\nfor address; do :; done\necho "$address" > "$RUNNER_TEMP/address"\n'
        'cp "$RUNNER_TEMP/script.js" "$RUNNER_TEMP/declaration-data.js"\n'
    )
    curl.chmod(0o755)
    result = subprocess.run(
        ["bash", "-c", step["run"]],
        cwd=REPOSITORY,
        env=os.environ
        | {"PATH": f"{tmp_path}:{os.environ['PATH']}", "RUNNER_TEMP": str(tmp_path)},
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == (0 if known else 1), result.stderr
    assert ("::error title=doc-gen changed" in result.stdout) is not known
    manifest = json.loads((REPOSITORY / "docbuild/lake-manifest.json").read_text())
    (package,) = [item for item in manifest["packages"] if "doc-gen" in item["name"]]
    address = (tmp_path / "address").read_text().strip()
    assert address.startswith("https://raw.githubusercontent.com/")
    assert address.endswith(f"/doc-gen4/{package['rev']}/static/declaration-data.js")
