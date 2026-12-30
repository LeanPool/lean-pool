"""End-to-end tests for the exposition site generator."""

from __future__ import annotations

import gc
import gzip
import json
import weakref
from pathlib import Path
from types import SimpleNamespace

import pytest
from click.testing import CliRunner

from lean_pool.exposition import __main__ as command_line
from lean_pool.exposition import generate
from lean_pool.exposition.__main__ import cli
from lean_pool.exposition.generate import (
    CommandTables,
    SiteSummary,
    build_project_shard,
    generate_site,
    index_dump,
    read_records,
)

ALPHA_ONE = """lemma a1 : True := trivial

theorem a2 : True := a1

/-- Third. -/
def a3 : Nat :=
  2
"""

ALPHA_TWO = """theorem a4 : True := by
  exact a2
"""

BETA = """def b1 : Nat := 1

lemma b2 : b1 = 1 := rfl

private theorem b3 : True := trivial
"""

PROJECTS_YML = """projects:
  - slug: alpha-project
    title: Alpha & Co
    entry_module: LeanPool.Alpha
    provenance: AI
    authors:
      - Ada Lovelace
    license: Apache-2.0
    branch: order theory
    summary: Toy project.
    tags:
      - toy
    msc:
      - 06B35
    status: verified
    source:
      title: A Paper
      doi: 10.1000/xyz
      github_repo: ada/alpha
    main_declarations:
      - a2
      - a3
    main_results:
      - declaration: a2
        informal: Truth holds, twice.
      - declaration: NotInShard.thm
        informal: An unresolved headline.
"""

TEMPLATE = (
    "<title>${TITLE}</title>"
    '<div data-slug="${SLUG}">${TITLE}</div>'
    "<script>const label = `${d.name}`;</script>"
)

# Deliberately out of source order; ids are assigned after sorting by
# (module, line, name). a4 carries a dangling and a self dependency.
RECORDS = [
    {
        "id": "a4",
        "n": "a4",
        "m": "LeanPool.Alpha.Two",
        "k": "theorem",
        "r": [1, 0, 2, 10],
        "s": [1, 8],
        "deps": ["a2", "a4", "Missing.dep"],
        "ext": 3,
    },
    {
        "id": "a2",
        "n": "a2",
        "m": "LeanPool.Alpha.One",
        "k": "theorem",
        "r": [3, 0, 3, 23],
        "s": [3, 8],
        "deps": ["a1"],
        "ext": 2,
    },
    {
        "id": "a1",
        "n": "a1",
        "m": "LeanPool.Alpha.One",
        "k": "theorem",
        "r": [1, 0, 1, 26],
        "s": [1, 6],
        "deps": [],
        "tdeps": [],
        "ext": 1,
    },
    {
        "id": "a3",
        "n": "a3",
        "m": "LeanPool.Alpha.One",
        "k": "def",
        "r": [5, 0, 7, 3],
        "s": [6, 4],
        "d": "Third.",
        "deps": [],
        "ext": 0,
    },
    {
        "id": "b1",
        "n": "b1",
        "m": "LeanPool.Beta",
        "k": "def",
        "r": [1, 0, 1, 17],
        "s": [1, 4],
        "deps": [],
        "ext": 0,
    },
    {
        "id": "b2",
        "n": "b2",
        "m": "LeanPool.Beta",
        "k": "theorem",
        "r": [3, 0, 3, 24],
        "s": [3, 6],
        "deps": ["b1"],
        "ext": 1,
    },
    {
        "id": "_private.LeanPool.Beta.0.b3",
        "n": "b3",
        "m": "LeanPool.Beta",
        "k": "theorem",
        "r": [5, 0, 5, 36],
        "s": [5, 16],
        "p": True,
        "deps": [],
        "ext": 1,
    },
]


def _write_inputs(tmp_path: Path) -> tuple[Path, Path, Path, Path, Path]:
    """Create the fake repo, static, templates, dump, and commands files."""
    repo = tmp_path / "repo"
    (repo / "LeanPool" / "Alpha").mkdir(parents=True)
    (repo / "LeanPool" / "Alpha" / "One.lean").write_text(ALPHA_ONE)
    (repo / "LeanPool" / "Alpha" / "Two.lean").write_text(ALPHA_TWO)
    (repo / "LeanPool" / "Beta.lean").write_text(BETA)
    (repo / "LeanPool" / "projects.yml").write_text(PROJECTS_YML)
    static = tmp_path / "static"
    (static / "decls").mkdir(parents=True)
    (static / "assets").mkdir()
    (static / "index.html").write_text("LANDING")
    (static / "decls" / "index.html").write_text("DECLS")
    (static / "assets" / "style.css").write_text("/*css*/")
    templates = tmp_path / "templates"
    templates.mkdir()
    (templates / "project.html").write_text(TEMPLATE)
    dump = tmp_path / "dump.jsonl"
    dump.write_text("\n".join(json.dumps(record) for record in RECORDS) + "\n")
    commands = tmp_path / "commands.jsonl"
    commands.write_text(
        json.dumps(
            {
                "m": "LeanPool.Alpha.One",
                "c": [
                    {"t": "c", "s": 0, "e": 10, "k": "ns", "ns": "A", "q": "A"},
                    {
                        "t": "d",
                        "s": 0,
                        "e": 26,
                        "n": ["a1"],
                        "ed": [[17, 26, ":= sorry"]],
                    },
                    {"t": "d", "s": 30, "e": 40, "n": ["NotExposed.x"]},
                    {
                        "t": "c",
                        "s": 50,
                        "e": 60,
                        "k": "nota",
                        "kn": ["Alpha.termX"],
                        "nd": ["a3", "Unknown.y"],
                    },
                ],
            }
        )
        + "\n"
    )
    return repo, static, templates, dump, commands


@pytest.fixture
def site(tmp_path: Path) -> tuple[Path, SiteSummary]:
    """Generate the site from the synthetic dump; return (out_dir, summary)."""
    repo, static, templates, dump, commands = _write_inputs(tmp_path)
    out = tmp_path / "out"
    summary = generate_site(
        dump,
        repo,
        out,
        commit="deadbeef",
        commands_path=commands,
        static_dir=static,
        templates_dir=templates,
    )
    return out, summary


def _load(out: Path, relative: str) -> dict:
    """Load one generated JSON file, compressed or not."""
    content = (out / relative).read_bytes()
    return json.loads(gzip.decompress(content) if relative.endswith(".gz") else content)


def test_summary_totals(site: tuple[Path, SiteSummary]) -> None:
    """The returned summary reports pool-wide totals."""
    _, summary = site
    assert summary == SiteSummary(projects=2, decls=7, edges=3)


def test_project_shard_schema_and_stats(site: tuple[Path, SiteSummary]) -> None:
    """The Alpha shard has schema key order, stats, layout, and remapped deps."""
    out, _ = site
    shard = _load(out, "data/projects/Alpha.json.gz")
    assert list(shard) == [
        "schema",
        "project",
        "commit",
        "title",
        "provenance",
        "card",
        "mainResults",
        "stats",
        "modules",
        "moduleData",
        "layers",
        "decls",
    ]
    assert shard["commit"] == "deadbeef"
    assert len(shard["moduleData"]) == len(shard["modules"])
    assert shard["schema"] == 1
    assert shard["project"] == "Alpha"
    assert shard["title"] == "Alpha & Co"
    assert shard["provenance"] == "AI"
    assert shard["stats"] == {
        "nodes": 4,
        "loc": 9,  # One.lean (7 lines) + Two.lean (2 lines)
        "edges": 2,
        "maxDepth": 2,
        "avgDepth": 0.75,
        "kinds": {"theorem": 2, "def": 1, "lemma": 1},
    }
    assert shard["modules"] == ["LeanPool.Alpha.One", "LeanPool.Alpha.Two"]
    assert shard["layers"] == [2, 1, 1]
    names = [node["name"] for node in shard["decls"]]
    assert names == ["a1", "a2", "a3", "a4"]
    a4 = shard["decls"][3]
    assert a4["deps"] == [1]  # dangling and self deps dropped, id remapped
    assert a4["layer"] == 2
    assert a4["module"] == 1
    assert shard["decls"][1]["deps"] == [0]


def test_command_tables_remapped(site: tuple[Path, SiteSummary]) -> None:
    """ModuleData carries command entries with names remapped to shard ids."""
    out, _ = site
    shard = _load(out, "data/projects/Alpha.json.gz")
    module_data = shard["moduleData"]
    assert [set(row) for row in module_data] == [
        {"imports", "uses", "commands"} for _ in module_data
    ]
    one = module_data[0]["commands"]
    # The a1 decl command: names remapped to ids, unknown names dropped.
    decl_entries = [entry for entry in one if entry["t"] == "d"]
    assert decl_entries[0]["d"] == [0]
    assert "n" not in decl_entries[0]
    assert decl_entries[0]["ed"] == [[17, 26, ":= sorry"]]
    # The non-exposed decl command was dropped entirely.
    assert all(entry["d"] for entry in decl_entries)
    # Context entry passes through; notation deps are remapped.
    context_entries = [entry for entry in one if entry["t"] == "c"]
    assert context_entries[0]["k"] == "ns"
    nota = [entry for entry in one if entry.get("k") == "nota"][0]
    assert nota["nd"] == [2]


def test_card_and_main_results(site: tuple[Path, SiteSummary]) -> None:
    """Shards carry the registry card and resolved main results (schema 1.1)."""
    out, _ = site
    shard = _load(out, "data/projects/Alpha.json.gz")
    assert shard["card"] == {
        "authors": ["Ada Lovelace"],
        "license": "Apache-2.0",
        "branch": "order theory",
        "summary": "Toy project.",
        "tags": ["toy"],
        "msc": ["06B35"],
        "status": "verified",
        "source": {
            "title": "A Paper",
            "doi": "10.1000/xyz",
            "github_repo": "ada/alpha",
        },
    }
    # a2 (id 1) keeps its informal text; a3 (id 2) comes from
    # main_declarations only; the unknown name stays unresolved with id null.
    assert shard["mainResults"] == [
        {"id": 1, "name": "a2", "informal": "Truth holds, twice."},
        {"id": None, "name": "NotInShard.thm", "informal": "An unresolved headline."},
        {"id": 2, "name": "a3"},
    ]
    decls = shard["decls"]
    assert decls[1].get("main") is True
    assert decls[2].get("main") is True
    assert "main" not in decls[0]
    beta = _load(out, "data/projects/Beta.json.gz")
    assert beta["card"] is None
    assert beta["mainResults"] == []


def test_declaration_nodes(site: tuple[Path, SiteSummary]) -> None:
    """Node rows carry refined kinds, statements, docs, and privacy flags."""
    out, _ = site
    alpha = _load(out, "data/projects/Alpha.json.gz")["decls"]
    assert alpha[0]["kind"] == "lemma"
    assert alpha[0]["statement"] == "lemma a1 : True"
    assert alpha[2]["doc"] == "Third."
    assert alpha[2]["statement"] == "def a3 : Nat"
    assert alpha[2]["line"] == 5
    assert alpha[2]["endLine"] == 7
    assert list(alpha[2]) == [
        "name",
        "kind",
        "module",
        "line",
        "endLine",
        "doc",
        "statement",
        "deps",
        "ext",
        "layer",
        "order",
        "main",  # a3 is one of the card's main declarations
    ]
    # a1 is a lemma: it carries statement-only deps for the minimal builder.
    assert alpha[0]["tdeps"] == []
    beta = _load(out, "data/projects/Beta.json.gz")["decls"]
    b3 = beta[2]
    assert b3["full"] == "_private.LeanPool.Beta.0.b3"
    assert b3["private"] is True
    assert b3["statement"] == "theorem b3 : True"
    assert list(b3) == [
        "name",
        "full",
        "kind",
        "module",
        "line",
        "endLine",
        "statement",
        "private",
        "deps",
        "ext",
        "layer",
        "order",
    ]


def test_index_json(site: tuple[Path, SiteSummary]) -> None:
    """index.json carries the commit, totals, and per-project rows by slug."""
    out, _ = site
    index = _load(out, "data/index.json")
    assert index["schema"] == 1
    assert index["commit"] == "deadbeef"
    assert index["generated"].endswith("Z")
    assert index["totals"] == {
        "projects": 2,
        "decls": 7,
        "loc": 14,
        "edges": 3,
        "maxDepth": 2,
        "kinds": {"theorem": 3, "def": 2, "lemma": 2},
    }
    assert [row["slug"] for row in index["projects"]] == ["Alpha", "Beta"]
    assert index["projects"][0] == {
        "slug": "Alpha",
        "title": "Alpha & Co",
        "provenance": "AI",
        "nodes": 4,
        "loc": 9,
        "edges": 2,
        "maxDepth": 2,
        "avgDepth": 0.75,
        "authors": ["Ada Lovelace"],
        "license": "Apache-2.0",
        "branch": "order theory",
        "mainResults": 3,
    }
    beta_row = index["projects"][1]
    assert beta_row["title"] is None  # pseudo-project: no registry card
    assert beta_row["provenance"] is None
    assert beta_row["avgDepth"] == 0.33
    assert beta_row["loc"] == 5
    assert beta_row["authors"] is None
    assert beta_row["license"] is None
    assert beta_row["mainResults"] == 0


def test_declaration_index(site: tuple[Path, SiteSummary]) -> None:
    """Index rows carry the viewer columns and per-node graph metrics.

    Row layout: [name, kindIdx, projectIdx, declId, main, deps, dependents,
    depCone, dependentCone]. In Alpha the chain is a4 -> a2 -> a1, so a1 has
    two transitive dependents and a4 a two-node dependency cone.
    """
    out, _ = site
    parts = [_load(out, f"data/decls-{part}.json.gz") for part in range(8)]
    for part in parts:
        assert part["schema"] == 1
        assert part["commit"] == _load(out, "data/index.json")["commit"]
        assert part["kinds"] == ["theorem", "def", "lemma"]
        assert part["projects"] == ["Alpha", "Beta"]
    assert [row for part in parts for row in part["decls"]] == [
        ["a1", 2, 0, 0, 0, 0, 1, 0, 2],
        ["a2", 0, 0, 1, 1, 1, 1, 1, 1],
        ["a3", 1, 0, 2, 1, 0, 0, 0, 0],
        ["a4", 0, 0, 3, 0, 1, 0, 2, 0],
        ["b1", 1, 1, 0, 0, 0, 1, 0, 1],
        ["b2", 2, 1, 1, 0, 1, 0, 1, 0],
        ["b3", 0, 1, 2, 0, 0, 0, 0, 0],
    ]


def test_static_copy_and_project_pages(site: tuple[Path, SiteSummary]) -> None:
    """Static files are copied verbatim; project pages are instantiated."""
    out, _ = site
    assert (out / "index.html").read_text() == "LANDING"
    assert (out / "decls" / "index.html").read_text() == "DECLS"
    assert (out / "assets" / "style.css").read_text() == "/*css*/"
    alpha_page = (out / "p" / "Alpha" / "index.html").read_text()
    assert "<title>Alpha &amp; Co</title>" in alpha_page
    assert 'data-slug="Alpha"' in alpha_page
    assert "`${d.name}`" in alpha_page  # JS template literals survive
    beta_page = (out / "p" / "Beta" / "index.html").read_text()
    assert "<title>Beta</title>" in beta_page  # title falls back to the slug
    assert 'data-slug="Beta"' in beta_page


def test_missing_static_directory_raises(tmp_path: Path) -> None:
    """A missing static directory fails loudly instead of emitting a site."""
    repo, _, templates, dump, _commands = _write_inputs(tmp_path)
    with pytest.raises(FileNotFoundError, match="static asset directory"):
        generate_site(
            dump,
            repo,
            tmp_path / "out2",
            static_dir=tmp_path / "no-such-static",
            templates_dir=templates,
        )


def test_module_order_follows_imports_not_alphabet(tmp_path: Path) -> None:
    """Modules are emitted after the modules they import, in source order.

    Ordering alphabetically instead puts unrelated modules in an order Lean
    never elaborates, which changes which instances and notations are in
    scope and can silently break the assembled minimal file.
    """
    from lean_pool.exposition.generate import SourceCache, _closed_module_list

    repo = tmp_path / "repo"
    (repo / "LeanPool" / "Zeta").mkdir(parents=True)
    # Alphabetically Apex < Zulu, but Zulu is imported by Apex.
    (repo / "LeanPool" / "Zeta" / "Zulu.lean").write_text("def z : Nat := 0\n")
    (repo / "LeanPool" / "Zeta" / "Apex.lean").write_text(
        "public import LeanPool.Zeta.Zulu\ndef a : Nat := z\n"
    )
    modules, _ = _closed_module_list("Zeta", ["LeanPool.Zeta.Apex"], SourceCache(repo))
    assert modules == ["LeanPool.Zeta.Zulu", "LeanPool.Zeta.Apex"]


def test_command_line_reports_totals_and_peak_memory(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A runner out of memory dies silently, so each run prints how much it used."""
    repo, _, _, dump, commands = _write_inputs(tmp_path)
    arguments = ["--dump", dump, "--commands", commands, "--repo-root", repo]
    arguments += ["--out", tmp_path / "out", "--commit", "deadbeef"]
    monkeypatch.setattr(command_line, "peak_memory_gibibytes", lambda: 2.44)
    result = CliRunner().invoke(cli, [str(argument) for argument in arguments])
    assert result.exit_code == 0, result.output
    totals, peak = result.output.splitlines()[-2:]
    assert totals.startswith("Wrote 2 projects (")
    assert peak == "Peak memory of the largest process: 2.4 GiB"


def test_dump_is_indexed_by_project_without_keeping_records(tmp_path: Path) -> None:
    """Offsets are bytes, the first record of an id wins, blank lines are skipped."""
    records = [
        {"id": "Alpha.é", "m": "LeanPool.Alpha.One"},
        {"id": "Beta.b", "m": "LeanPool.Beta"},
        {"id": "Alpha.é", "m": "LeanPool.Alpha.Two"},
        {"id": "Alpha.z", "m": "LeanPool.Alpha.Two"},
    ]
    lines = [json.dumps(record, ensure_ascii=False) for record in records]
    dump = tmp_path / "dump.jsonl"
    dump.write_text("\n\n".join(lines) + "\n", encoding="utf-8")
    offsets = index_dump(dump)
    assert list(offsets) == ["Alpha", "Beta"]
    assert all(isinstance(offset, int) for offset in offsets["Alpha"])
    assert read_records(dump, offsets["Alpha"]) == [records[0], records[3]]
    assert read_records(dump, offsets["Beta"]) == [records[1]]


def test_command_tables_are_parsed_on_demand(tmp_path: Path) -> None:
    """The last table of a module wins, as when all were loaded at once."""
    commands = tmp_path / "commands.jsonl"
    tables = [
        {"m": "LeanPool.Alpha", "c": [{"t": "o"}]},
        {"m": "LeanPool.Beta", "c": [{"t": "é"}]},
        {"m": "LeanPool.Alpha", "c": [{"t": "n"}]},
    ]
    commands.write_text(
        "".join(json.dumps(table, ensure_ascii=False) + "\n" for table in tables),
        encoding="utf-8",
    )
    loaded = CommandTables(commands)
    assert loaded.get("LeanPool.Alpha", []) == [{"t": "n"}]
    assert loaded.get("LeanPool.Beta", []) == [{"t": "é"}]
    assert loaded.get("LeanPool.Gamma", []) == []
    assert CommandTables(None).get("LeanPool.Alpha", []) == []


@pytest.mark.parametrize(
    ("platform", "reported"), [("linux", 3 * 1024**2), ("darwin", 3 * 1024**3)]
)
def test_peak_memory_reads_each_platform_unit(
    monkeypatch: pytest.MonkeyPatch, platform: str, reported: int
) -> None:
    """Linux reports the peak in KiB and macOS in bytes; the larger process counts."""
    peaks = {"self": SimpleNamespace(ru_maxrss=1)}
    peaks["children"] = SimpleNamespace(ru_maxrss=reported)
    # A stand-in for the module, which is absent where these tests may also run.
    module = SimpleNamespace(
        RUSAGE_SELF="self", RUSAGE_CHILDREN="children", getrusage=peaks.get
    )
    monkeypatch.setattr(command_line.sys, "platform", platform)
    monkeypatch.setattr(command_line, "resource", module)
    assert command_line.peak_memory_gibibytes() == 3.0


def test_generation_runs_where_peak_memory_is_not_reported(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Windows has no ``resource`` module; the totals are still the last line."""
    monkeypatch.setattr(command_line, "resource", None)
    assert command_line.peak_memory_gibibytes() is None
    repo, _, _, dump, commands = _write_inputs(tmp_path)
    arguments = ["--dump", dump, "--commands", commands, "--repo-root", repo]
    arguments += ["--out", tmp_path / "out"]
    result = CliRunner().invoke(cli, [str(argument) for argument in arguments])
    assert result.exit_code == 0, result.output
    assert result.output.splitlines()[-1].startswith("Wrote 2 projects (")


def test_each_shard_is_released_before_the_next_is_built(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A process keeps a project's summary and rows, but not its full shard."""

    class Shard(dict):
        """A shard that can be weakly referenced."""

    built: list[weakref.ref] = []

    def alive() -> list[str]:
        gc.collect()
        return [shard["project"] for shard in (ref() for ref in built) if shard]

    def tracked_shard(*arguments: object, **options: object) -> Shard:
        assert alive() == []
        shard = Shard(build_project_shard(*arguments, **options))
        built.append(weakref.ref(shard))
        return shard

    monkeypatch.setattr(generate, "build_project_shard", tracked_shard)
    repo, _, _, dump, commands = _write_inputs(tmp_path)
    writer = generate.ShardWriter(
        dump, repo, tmp_path / "out", "main", {}, CommandTables(commands)
    )
    kept = [writer.write(slug, at) for slug, at in index_dump(dump).items()]
    assert alive() == []
    assert len(kept) == len(built) == 2


def test_a_project_that_cannot_be_built_fails_the_site(tmp_path: Path) -> None:
    """An error in a worker process must not leave a site without the project."""
    repo, static, templates, dump, commands = _write_inputs(tmp_path)
    lines = dump.read_text().splitlines()
    record = json.loads(lines[-1])
    del record["k"]
    dump.write_text("\n".join([*lines[:-1], json.dumps(record)]) + "\n")
    with pytest.raises(KeyError):
        generate_site(
            dump,
            repo,
            tmp_path / "out",
            commands_path=commands,
            static_dir=static,
            templates_dir=templates,
        )
