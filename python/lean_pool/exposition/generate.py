"""Orchestrate generation of the static exposition site.

Reads the extractor JSONL dump, the project registry
(``LeanPool/projects/``) and the Lean sources under the repository root,
computes per-project layered layouts and statistics, and writes the site
described in ``SCHEMA.md``: ``data/projects/<Project>.json.gz`` shards,
``data/index.json``, ``data/decls-<part>.json.gz``, static assets copied verbatim from
``static/``, and one instantiated ``p/<Project>/index.html`` per project.
"""

from __future__ import annotations

import gzip
import html
import json
import logging
import shutil
import string
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path

from lean_pool.documentation_search import MAXIMUM_PART_CHARACTERS
from lean_pool.exposition.cones import compute_cone_metrics
from lean_pool.exposition.layout import compute_layout
from lean_pool.exposition.source_reader import read_source, statement_slice
from lean_pool.exposition.source_text import (
    ModuleSkeleton,
    SourceFile,
    module_skeleton,
)
from lean_pool.registry import load_document

logger = logging.getLogger(__name__)

PACKAGE_DIRECTORY = Path(__file__).resolve().parent
DEFAULT_STATIC_DIRECTORY = PACKAGE_DIRECTORY / "static"
DEFAULT_TEMPLATES_DIRECTORY = PACKAGE_DIRECTORY / "templates"
GZIP_LEVEL = 6
# The largest project holds a third of all dependencies, so more processes would only
# wait for it, and it needs much of a runner's memory.
WORKERS = 3
# The viewer asks for as many (`PART_COUNT` in `viewer.js`).
DECLARATION_PARTS = 8


CARD_SOURCE_FIELDS = ("title", "authors", "doi", "arxiv", "url", "github_repo")
# What the pool-wide index and the project pages read from a shard.
SHARD_SUMMARY_KEYS = ("title", "provenance", "card", "mainResults", "stats")


@dataclass
class ProjectCard:
    """Registry metadata for one project (from the project registry)."""

    title: str | None
    provenance: str | None
    card: dict | None = None
    main_declarations: list[str] | None = None
    main_results: list[dict] | None = None


@dataclass
class SiteSummary:
    """Totals reported after a site generation run."""

    projects: int
    decls: int
    edges: int


class SourceCache:
    """Read Lean source files by module name, holding one of them at a time.

    The sources of the largest project take 3.7 GB. Its declarations come module by
    module, and all that is needed of the other files is what they import.
    """

    def __init__(self, repo_root: Path) -> None:
        """Remember the repository root that module paths resolve against."""
        self.repo_root = repo_root
        self._module: str | None = None
        self._source: SourceFile | None = None
        self._skeletons: dict[str, ModuleSkeleton | None] = {}

    def get(self, module: str) -> SourceFile | None:
        """Return the parsed source for ``module``, or ``None`` if missing."""
        if module != self._module:
            self._source = None
            path = self.repo_root.joinpath(*module.split(".")).with_suffix(".lean")
            if path.is_file():
                self._source = read_source(path.read_text(encoding="utf-8"))
            else:
                logger.warning("source file missing for module %s: %s", module, path)
            self._module = module
            if module not in self._skeletons:
                source = self._source
                self._skeletons[module] = module_skeleton(source) if source else None
        return self._source

    def skeleton(self, module: str) -> ModuleSkeleton | None:
        """Return the imports of ``module``, or ``None`` if its source is missing."""
        if module not in self._skeletons:
            self.get(module)
        return self._skeletons[module]


def project_for_module(module: str) -> str:
    """Return the project slug a module belongs to (second name component)."""
    parts = module.split(".")
    return parts[1] if len(parts) > 1 else parts[0]


def _line_offsets(path: Path) -> Iterator[tuple[int, bytes]]:
    """Yield the byte offset and content of every non-blank line."""
    with Path(path).open("rb") as lines:
        offset = 0
        for line in lines:
            if line.strip():
                yield offset, line
            offset += len(line)


def index_dump(dump_path: Path) -> dict[str, list[int]]:
    """Locate each project's records in the extractor JSONL dump.

    Returns the byte offsets of the records, per project slug, in dump
    order. Records are deduplicated by ``id`` (first occurrence wins): a
    constant declared textually in two modules would otherwise become two
    nodes. Only the offsets are kept, so the pool's records are never in
    memory together.
    """
    offsets: dict[str, list[int]] = {}
    seen_ids: set[str] = set()
    for offset, line in _line_offsets(dump_path):
        record = json.loads(line)
        if record["id"] in seen_ids:
            logger.warning("duplicate dump record dropped: %s", record["id"])
            continue
        seen_ids.add(record["id"])
        offsets.setdefault(project_for_module(record["m"]), []).append(offset)
    return offsets


def read_records(dump_path: Path, offsets: list[int]) -> list[dict]:
    """Parse the dump records that start at ``offsets``."""
    with Path(dump_path).open("rb") as dump_file:
        records = []
        for offset in offsets:
            dump_file.seek(offset)
            records.append(json.loads(dump_file.readline()))
    return records


def _card_payload(entry: dict) -> dict:
    """Build the shard ``card`` object (schema 1.1) from a registry entry."""
    card: dict = {}
    for field in ("authors", "license", "branch", "summary", "tags", "msc", "status"):
        value = entry.get(field)
        if value:
            card[field] = value
    source = entry.get("source") or {}
    source_payload = {
        field: source[field] for field in CARD_SOURCE_FIELDS if source.get(field)
    }
    if source_payload:
        card["source"] = source_payload
    return card


def load_project_cards(projects_yml_path: Path) -> dict[str, ProjectCard]:
    """Load registry metadata per project, keyed by entry-module last component."""
    if (
        not projects_yml_path.is_file()
        and not (projects_yml_path.parent / "projects").is_dir()
    ):
        logger.warning("project registry not found: %s", projects_yml_path)
        return {}
    data = load_document(projects_yml_path)
    cards: dict[str, ProjectCard] = {}
    for entry in data.get("projects", []):
        entry_module = entry.get("entry_module") or ""
        if not entry_module:
            continue
        slug = entry_module.split(".")[-1]
        main_results = [
            {
                "declaration": result.get("declaration"),
                "informal": result.get("informal"),
            }
            for result in entry.get("main_results") or []
            if result.get("declaration")
        ]
        cards[slug] = ProjectCard(
            title=entry.get("title"),
            provenance=entry.get("provenance"),
            card=_card_payload(entry),
            main_declarations=list(entry.get("main_declarations") or []),
            main_results=main_results,
        )
    return cards


def _resolve_main_results(card: ProjectCard | None, nodes: list[dict]) -> list[dict]:
    """Resolve card main declarations/results to node ids (schema 1.1).

    Returns one entry per declaration in the union of ``main_declarations``
    and ``main_results``, keeping the informal statement when the card has
    one. Resolved ids also flag their node with ``main: true``.
    """
    if card is None:
        return []
    informal_by_name = {
        result["declaration"]: result.get("informal")
        for result in card.main_results or []
    }
    names: list[str] = list(informal_by_name)
    for name in card.main_declarations or []:
        if name not in informal_by_name:
            names.append(name)
    id_by_name: dict[str, int] = {}
    for node_id, node in enumerate(nodes):
        id_by_name.setdefault(node.get("full", node["name"]), node_id)
        id_by_name.setdefault(node["name"], node_id)
    resolved = []
    for name in names:
        node_id = id_by_name.get(name)
        if node_id is None:
            logger.warning("main declaration not found in shard: %s", name)
        else:
            nodes[node_id]["main"] = True
        entry: dict = {"id": node_id, "name": name}
        informal = informal_by_name.get(name)
        if informal:
            entry["informal"] = informal
        resolved.append(entry)
    return resolved


def _sorted_records(records: list[dict]) -> list[dict]:
    """Order records by (module, start line, name) — the shard id order."""
    return sorted(
        records, key=lambda record: (record["m"], record["r"][0], record["n"])
    )


def _remap_dependencies(records: list[dict], key: str = "deps") -> list[list[int]]:
    """Map dependency ids under ``key`` to shard-local indices.

    Dangling and self references are dropped. Records without the key yield
    an empty list.
    """
    index_of = {record["id"]: index for index, record in enumerate(records)}
    dependency_lists: list[list[int]] = []
    for index, record in enumerate(records):
        indices = {
            index_of[dependency]
            for dependency in record.get(key, [])
            if dependency in index_of
        }
        indices.discard(index)
        dependency_lists.append(sorted(indices))
    return dependency_lists


def _refined_kind_and_statement(
    record: dict, source: SourceFile | None
) -> tuple[str, str]:
    """Refine the extractor kind and slice the statement from the source."""
    if source is None:
        return record["k"], ""
    return statement_slice(source, record["r"], record["s"], record["k"])


# Declarations whose proofs the minimal Lean file replaces with `sorry`.
PROOF_KINDS = frozenset({"theorem", "lemma"})


class CommandTables:
    """The extractor's per-module command tables (JSONL), parsed on demand.

    Maps a module name to its command entry list; empty when no command
    file was provided (the minimal-file builder then has no replay data and
    the frontend hides the feature). Only each table's position is kept, so
    one project's tables are in memory at a time.
    """

    def __init__(self, commands_path: Path | None) -> None:
        """Record where each module's table starts (the last one wins)."""
        self._path = commands_path
        self._offsets: dict[str, int] = {}
        if commands_path is not None:
            for offset, line in _line_offsets(commands_path):
                self._offsets[json.loads(line)["m"]] = offset

    def get(self, module: str, default: list[dict]) -> list[dict]:
        """Return the command entries of ``module``, or ``default``."""
        offset = self._offsets.get(module)
        if offset is None or self._path is None:
            return default
        with Path(self._path).open("rb") as command_file:
            command_file.seek(offset)
            return json.loads(command_file.readline())["c"]


def _keeps_body(node: dict) -> bool:
    """Whether a minimal file emits this body (``bodyEmitted`` in ``minimal.js``)."""
    return node.get("alias") is True or node["kind"] not in PROOF_KINDS


def _remap_command_entries(
    entries: list[dict], id_by_name: dict[str, int], nodes: list[dict]
) -> list[dict]:
    """Remap a module's command entries to shard-local declaration ids.

    Declaration entries whose names are all unknown (non-exposed) are
    dropped — the builder skips those command spans entirely, like
    LMLExposition's `skip` class. Notation expansion deps are remapped the
    same way. A command that only proves loses its `sd`: the builder follows
    those from a body that it emits, and they can outweigh the rest of a shard.
    """
    remapped: list[dict] = []
    for entry in entries:
        if entry.get("t") == "d":
            ids = sorted(
                {id_by_name[name] for name in entry.get("n", []) if name in id_by_name}
            )
            if not ids:
                continue
            new_entry = {
                key: value for key, value in entry.items() if key not in ("n", "sd")
            }
            new_entry["d"] = ids
            if entry.get("sd") and any(_keeps_body(nodes[index]) for index in ids):
                new_entry["sd"] = sorted(
                    {
                        id_by_name[name]
                        for name in entry["sd"]
                        if name in id_by_name and id_by_name[name] not in ids
                    }
                )
            remapped.append(new_entry)
        else:
            new_entry = dict(entry)
            if "nd" in new_entry:
                new_entry["nd"] = sorted(
                    {id_by_name[name] for name in new_entry["nd"] if name in id_by_name}
                )
            remapped.append(new_entry)
    return remapped


def _build_node(
    record: dict,
    kind: str,
    statement: str,
    module_index: int,
    dependencies: list[int],
    type_dependencies: list[int] | None,
    layer: int,
    order: int,
) -> dict:
    """Build one shard ``decls`` entry with the schema's key order."""
    node: dict = {"name": record["n"]}
    if record["id"] != record["n"]:
        node["full"] = record["id"]
    node["kind"] = kind
    node["module"] = module_index
    node["line"] = record["r"][0]
    node["endLine"] = record["r"][2]
    if "d" in record:
        node["doc"] = record["d"]
    node["statement"] = statement
    if statement.startswith("alias"):
        # An `alias` keeps its body verbatim in the minimal file, so its
        # closure must follow value dependencies despite the theorem kind.
        node["alias"] = True
    if record.get("p"):
        node["private"] = True
    node["deps"] = dependencies
    if type_dependencies is not None and kind in PROOF_KINDS:
        node["tdeps"] = type_dependencies
    node["ext"] = record.get("ext", 0)
    node["layer"] = layer
    node["order"] = order
    return node


def _count_lines(path: Path) -> int:
    """Count raw newline-delimited lines in one file (``wc -l`` semantics)."""
    with path.open("rb") as handle:
        return sum(1 for _ in handle)


def count_project_loc(repo_root: Path, slug: str) -> int:
    """Total lines of Lean in ``LeanPool/<slug>.lean`` and ``LeanPool/<slug>/``.

    Counts every ``.lean`` file under the project directory, whether or not
    the extractor exposed declarations from it, so the figure matches what
    ``wc -l`` reports for the project tree.
    """
    pool_directory = Path(repo_root) / "LeanPool"
    paths = [pool_directory / f"{slug}.lean"]
    paths.extend(sorted((pool_directory / slug).rglob("*.lean")))
    return sum(_count_lines(path) for path in paths if path.is_file())


def _kind_counts(kinds: list[str]) -> dict[str, int]:
    """Count kinds, ordered by descending count then name for determinism."""
    counts = Counter(kinds)
    return dict(sorted(counts.items(), key=lambda item: (-item[1], item[0])))


def _closed_module_list(
    slug: str, project_modules: list[str], source_cache: SourceCache
) -> tuple[list[str], dict[int, ModuleSkeleton | None]]:
    """Close the module list under same-project imports; return skeletons.

    Modules without exposed declarations (notation- or attribute-only files)
    still contribute context commands, so the minimal-file builder needs
    their skeletons too; they are appended after the declaration-bearing
    modules.
    """
    project_prefix = f"LeanPool.{slug}."

    def imports_of(module: str) -> list[str]:
        """Same-project imports of one module, in source order."""
        skeleton = source_cache.skeleton(module)
        if skeleton is None:
            return []
        return [
            imported
            for imported in skeleton.local_imports
            if imported.startswith(project_prefix)
        ]

    def visit(root: str, placed: set[str], order: list[str]) -> None:
        """Append ``root``'s import closure, each module after its imports."""
        stack = [(root, False)]
        while stack:
            module, expanded = stack.pop()
            if module in placed:
                continue
            if expanded:
                placed.add(module)
                order.append(module)
                continue
            stack.append((module, True))
            for imported in reversed(imports_of(module)):
                if imported not in placed:
                    stack.append((imported, False))

    # The set: declaration-bearing modules closed under same-project imports.
    included: set[str] = set()
    for module in project_modules:
        visit(module, included, [])

    # The order: Lean's own, taken by walking the project's entry module and
    # emitting each module after the ones it imports. Ordering alphabetically
    # instead puts unrelated modules in an order Lean never elaborates, which
    # changes which instances and notations are in scope at a given point and
    # can silently break assembled files.
    placed: set[str] = set()
    order: list[str] = []
    visit(f"LeanPool.{slug}", placed, order)
    for module in project_modules:
        visit(module, placed, order)

    modules = [module for module in order if module in included]
    return modules, {
        index: source_cache.skeleton(module) for index, module in enumerate(modules)
    }


def build_project_shard(
    slug: str,
    records: list[dict],
    card: ProjectCard | None,
    source_cache: SourceCache,
    commit: str = "main",
    command_tables: CommandTables | None = None,
) -> dict:
    """Build one ``data/projects/<Project>.json.gz`` payload per SCHEMA.md."""
    command_tables = command_tables or CommandTables(None)
    ordered = _sorted_records(records)
    # In the records' order, which goes through the sources one after the other.
    statements = [
        _refined_kind_and_statement(record, source_cache.get(record["m"]))
        for record in ordered
    ]
    declaration_modules = sorted({record["m"] for record in ordered})
    modules, skeletons = _closed_module_list(slug, declaration_modules, source_cache)
    module_indices = {module: index for index, module in enumerate(modules)}
    dependency_lists = _remap_dependencies(ordered)
    type_dependency_lists = _remap_dependencies(ordered, key="tdeps")
    layout = compute_layout(dependency_lists)
    nodes = []
    for index, record in enumerate(ordered):
        kind, statement = statements[index]
        nodes.append(
            _build_node(
                record,
                kind,
                statement,
                module_indices[record["m"]],
                dependency_lists[index],
                type_dependency_lists[index] if "tdeps" in record else None,
                layout.node_layers[index],
                layout.node_orders[index],
            )
        )
    node_count = len(nodes)
    average = sum(layout.node_layers) / node_count if node_count else 0.0
    stats = {
        "nodes": node_count,
        "loc": count_project_loc(source_cache.repo_root, slug),
        "edges": sum(len(dependencies) for dependencies in dependency_lists),
        "maxDepth": max(layout.node_layers, default=0),
        "avgDepth": round(average, 2),
        "kinds": _kind_counts([node["kind"] for node in nodes]),
    }
    main_results = _resolve_main_results(card, nodes)
    id_by_name: dict[str, int] = {}
    for node_id, node in enumerate(nodes):
        id_by_name.setdefault(node.get("full", node["name"]), node_id)
    module_data = []
    for index in range(len(modules)):
        skeleton = skeletons[index]
        uses = sorted(
            module_indices[imported]
            for imported in (skeleton.local_imports if skeleton else [])
            if imported in module_indices
        )
        module_data.append(
            {
                "imports": skeleton.external_imports if skeleton else [],
                "uses": uses,
                "commands": _remap_command_entries(
                    command_tables.get(modules[index], []), id_by_name, nodes
                ),
            }
        )
    return {
        "schema": 1,
        "project": slug,
        "commit": commit,
        "title": card.title if card else None,
        "provenance": card.provenance if card else None,
        "card": card.card if card and card.card else None,
        "mainResults": main_results,
        "stats": stats,
        "modules": modules,
        "moduleData": module_data,
        "layers": layout.layer_sizes,
        "decls": nodes,
    }


def build_index(shards: dict[str, dict], commit: str) -> dict:
    """Build the ``data/index.json`` payload (projects sorted by slug).

    Reads only the ``SHARD_SUMMARY_KEYS`` of each shard.
    """
    project_rows = []
    total_kinds: Counter[str] = Counter()
    for slug in sorted(shards):
        shard = shards[slug]
        stats = shard["stats"]
        total_kinds.update(stats["kinds"])
        card = shard.get("card") or {}
        project_rows.append(
            {
                "slug": slug,
                "title": shard["title"],
                "provenance": shard["provenance"],
                "nodes": stats["nodes"],
                "loc": stats["loc"],
                "edges": stats["edges"],
                "maxDepth": stats["maxDepth"],
                "avgDepth": stats["avgDepth"],
                "authors": card.get("authors"),
                "license": card.get("license"),
                "branch": card.get("branch"),
                "mainResults": len(shard.get("mainResults") or []),
            }
        )
    totals = {
        "projects": len(project_rows),
        "decls": sum(row["nodes"] for row in project_rows),
        "loc": sum(row["loc"] for row in project_rows),
        "edges": sum(row["edges"] for row in project_rows),
        "maxDepth": max((row["maxDepth"] for row in project_rows), default=0),
        "kinds": dict(
            sorted(total_kinds.items(), key=lambda item: (-item[1], item[0]))
        ),
    }
    generated = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
    return {
        "schema": 1,
        "commit": commit,
        "generated": generated,
        "totals": totals,
        "projects": project_rows,
    }


def declaration_rows(nodes: list[dict]) -> list[list]:
    """Build one project's rows for the viewer, before pool-wide indices.

    Each row is ``[name, kind, declId, main, deps, dependents, depCone,
    dependentCone]``: the main-result flag (0/1), direct dependency and
    dependent counts, and the sizes of the transitive dependency and
    dependent cones within the project.
    """
    metrics = compute_cone_metrics([node["deps"] for node in nodes])
    return [
        [
            node["name"],
            node["kind"],
            declaration_id,
            1 if node.get("main") else 0,
            len(node["deps"]),
            metrics.dependent_counts[declaration_id],
            metrics.dependency_cone_sizes[declaration_id],
            metrics.dependent_cone_sizes[declaration_id],
        ]
        for declaration_id, node in enumerate(nodes)
    ]


def build_declaration_index(project_rows: dict[str, list[list]], index: dict) -> dict:
    """Build the compact index of all declarations for the viewer.

    Each row is ``[name, kindIdx, projectIdx, declId, main, deps,
    dependents, depCone, dependentCone]`` (schema 1.2). ``project_rows``
    holds every project's :func:`declaration_rows`, which this consumes.
    """
    kinds = list(index["totals"]["kinds"])
    kind_indices = {kind: position for position, kind in enumerate(kinds)}
    slugs = [row["slug"] for row in index["projects"]]
    rows = []
    for project_position, slug in enumerate(slugs):
        for row in project_rows.pop(slug):
            row[1:2] = [kind_indices[row[1]], project_position]
            rows.append(row)
    return {
        "schema": 1,
        "commit": index["commit"],
        "kinds": kinds,
        "projects": slugs,
        "decls": rows,
    }


def write_declaration_index(out_directory: Path, payload: dict) -> None:
    """Write the index as ``data/decls-<part>.json.gz``, each with a run of its rows.

    The viewer reads each file as one string, and Chrome's limit for a string is
    too short for the rows of the whole pool.
    """
    rows = payload["decls"]
    for part in range(DECLARATION_PARTS):
        start = len(rows) * part // DECLARATION_PARTS
        end = len(rows) * (part + 1) // DECLARATION_PARTS
        path = out_directory / "data" / f"decls-{part}.json.gz"
        characters = _write_json(path, payload | {"decls": rows[start:end]})
        if characters > MAXIMUM_PART_CHARACTERS:
            raise ValueError(
                f"{path.name} has {characters} characters, over "
                f"{MAXIMUM_PART_CHARACTERS}: raise DECLARATION_PARTS in generate.py "
                "and PART_COUNT in viewer.js"
            )


def _write_json(path: Path, payload: dict) -> int:
    """Write compact JSON (preserving insertion key order) to ``path``.

    A path ending in ``.gz`` gets it compressed, with neither the time nor a
    file name recorded, so that equal payloads give equal files.

    Returns:
        The number of characters that a reader of the JSON gets.
    """
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(payload, separators=(",", ":"), ensure_ascii=False)
    content = text.encode()
    if path.suffix == ".gz":
        content = gzip.compress(content, compresslevel=GZIP_LEVEL, mtime=0)
    path.write_bytes(content)
    return len(text)


def _write_project_pages(
    out_dir: Path, shards: dict[str, dict], template_path: Path
) -> None:
    """Instantiate ``templates/project.html`` once per project (title only)."""
    template = string.Template(template_path.read_text(encoding="utf-8"))
    for slug, shard in shards.items():
        title = shard["title"] or slug
        page = template.safe_substitute(SLUG=slug, TITLE=html.escape(title))
        page_directory = out_dir / "p" / slug
        page_directory.mkdir(parents=True, exist_ok=True)
        (page_directory / "index.html").write_text(page, encoding="utf-8")


@dataclass(frozen=True)
class ShardWriter:
    """Builds and writes the shard of one project at a time."""

    dump_path: Path
    repo_root: Path
    out_directory: Path
    commit: str
    cards: dict[str, dict]
    command_tables: CommandTables

    def write(self, slug: str, offsets: list[int]) -> tuple[dict, list[list]]:
        """Write a project's shard, and return what the pool-wide files need of it."""
        shard = build_project_shard(
            slug,
            read_records(self.dump_path, offsets),
            self.cards.get(slug),
            SourceCache(self.repo_root),
            self.commit,
            self.command_tables,
        )
        path = self.out_directory / "data" / "projects" / f"{slug}.json.gz"
        _write_json(path, shard)
        summary = {key: shard[key] for key in SHARD_SUMMARY_KEYS}
        return summary, declaration_rows(shard["decls"])

    def write_all(
        self, record_offsets: dict[str, list[int]]
    ) -> tuple[dict[str, dict], dict[str, list[list]]]:
        """Write every project's shard, those with the most declarations first."""
        results = {}
        order = sorted(record_offsets, key=lambda slug: -len(record_offsets[slug]))
        with ProcessPoolExecutor(
            WORKERS, initializer=_set_writer, initargs=(self,)
        ) as pool:
            futures = {
                pool.submit(_write_shard, slug, record_offsets[slug]): slug
                for slug in order
            }
            for future in as_completed(futures):
                results[futures[future]] = future.result()
        return (
            {slug: results[slug][0] for slug in record_offsets},
            {slug: results[slug][1] for slug in record_offsets},
        )


# Set once in each worker process: with every task it would be sent 700 times.
_writer: ShardWriter | None = None


def _set_writer(writer: ShardWriter) -> None:
    global _writer
    _writer = writer


def _write_shard(slug: str, offsets: list[int]) -> tuple[dict, list[list]]:
    assert _writer is not None
    return _writer.write(slug, offsets)


def generate_site(
    dump_path: Path,
    repo_root: Path,
    out_dir: Path,
    commit: str = "main",
    commands_path: Path | None = None,
    static_dir: Path | None = None,
    templates_dir: Path | None = None,
) -> SiteSummary:
    """Generate the whole static site; return the run's totals.

    ``static_dir`` and ``templates_dir`` default to the package's ``static/``
    and ``templates/`` directories; tests inject fakes through them.
    """
    static_directory = Path(static_dir) if static_dir else DEFAULT_STATIC_DIRECTORY
    templates_directory = (
        Path(templates_dir) if templates_dir else DEFAULT_TEMPLATES_DIRECTORY
    )
    template_path = templates_directory / "project.html"
    if not static_directory.is_dir():
        raise FileNotFoundError(f"static asset directory not found: {static_directory}")
    if not template_path.is_file():
        raise FileNotFoundError(f"project page template not found: {template_path}")
    record_offsets = index_dump(dump_path)
    cards = load_project_cards(Path(repo_root) / "LeanPool" / "projects.yml")
    out_directory = Path(out_dir)
    out_directory.mkdir(parents=True, exist_ok=True)
    shutil.copytree(static_directory, out_directory, dirs_exist_ok=True)
    # A process holds the records, sources and shard of one project at a time: the
    # pool-wide files need only each shard's summary and declaration rows.
    writer = ShardWriter(
        Path(dump_path),
        Path(repo_root),
        out_directory,
        commit,
        cards,
        CommandTables(commands_path),
    )
    summaries, project_rows = writer.write_all(record_offsets)
    index = build_index(summaries, commit)
    _write_json(out_directory / "data" / "index.json", index)
    write_declaration_index(out_directory, build_declaration_index(project_rows, index))
    _write_project_pages(out_directory, summaries, template_path)
    return SiteSummary(
        projects=index["totals"]["projects"],
        decls=index["totals"]["decls"],
        edges=index["totals"]["edges"],
    )
