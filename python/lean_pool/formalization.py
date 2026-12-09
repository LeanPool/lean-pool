"""Initialize and validate per-project formalization.yaml metadata."""

from __future__ import annotations

import argparse
import json
import re
from collections import Counter
from collections.abc import Iterator
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Any
from urllib.parse import urlsplit

import yaml
from jsonschema import Draft7Validator
from yaml.events import AliasEvent

from lean_pool.registry import (
    CARD_NAME,
    DIRECTORY,
    LEGACY,
    _UniqueLoader,
    combine,
    load_document,
)

FILENAME = "formalization.yaml"
VERSION = "v0.4"
# mathlib-initiative/formalization.yaml@99c678e569c7c4c0772db297c5ddd5e4c9b6322e
SCHEMA = Path(__file__).with_name("schemas") / "formalization-v0.4.schema.json"
MAX_BYTES = 256 * 1024
AI_CREDIT = re.compile(
    r"(?i)^(?:Aristotle|Claude\b.*|GPT-\w+.*|OpenAI|OpenCode agent sessions)$"
)
PROVENANCE = {
    "human": "Lean Pool records the proofs as human-written.",
    "AI": "Lean Pool records the proofs as predominantly AI-generated.",
    "mix": "Lean Pool records substantial human and AI contributions to the proofs.",
}
MANUSCRIPT_SUFFIXES = {".pdf", ".tex"}
DOI_IN_CITATION = re.compile(r"\bdoi:\s*(10\.\d{4,9}/[^\s,;]+)", re.IGNORECASE)
URL_IN_NOTE = re.compile(r"https?://[^\s<>()\[\]\"']+")


class _MetadataLoader(_UniqueLoader):
    """Keep metadata tree-shaped for JSON Schema validation."""

    def compose_node(self, parent: Any, index: Any) -> Any:
        """Reject aliases and preserve the registry loader's duplicate-key check."""
        if self.check_event(AliasEvent):
            raise ValueError("YAML aliases are not supported in formalization metadata")
        return super().compose_node(parent, index)


def _metadata_path(card: dict[str, Any]) -> Path:
    """Find the registered project root even when the entry module is deeper."""
    entry_module = card.get("entry_module")
    components = entry_module.split(".") if isinstance(entry_module, str) else []
    if (
        len(components) < 2
        or components[0] != "LeanPool"
        or not all(components)
        or "/" in components[1]
        or "\\" in components[1]
        or not components[1].isprintable()
    ):
        raise ValueError(f"{card['slug']}: invalid LeanPool project entry module")
    return Path("LeanPool", components[1], FILENAME)


def _card_declarations(card: dict[str, Any]) -> list[str]:
    return list(
        dict.fromkeys(
            card["main_declarations"]
            + [result["declaration"] for result in card["main_results"]]
        )
    )


def _same_repository(location: str, repository: str) -> bool:
    parsed = urlsplit(location)
    if parsed.hostname not in {
        "github.com",
        "www.github.com",
        "raw.githubusercontent.com",
    }:
        return False
    owner_and_name = "/".join(parsed.path.strip("/").split("/")[:2])
    return owner_and_name.casefold().removesuffix(".git") == repository.casefold()


def _formalization_url(card: dict[str, Any]) -> str:
    """Retain explicit repository and Lean source permalinks."""
    source = card["source"]
    repository = f"https://github.com/{source['github_repo']}"
    location = source.get("url")
    if not location or not _same_repository(location, source["github_repo"]):
        return repository
    path = urlsplit(location).path.strip("/")
    if len(path.split("/")) > 2 and Path(path).suffix.lower() in MANUSCRIPT_SUFFIXES:
        return repository
    return location


def _mathematical_citation(
    source: dict[str, Any], upstream: str, mathematical_source: str
) -> str | None:
    location = source.get("url")
    cited_doi = DOI_IN_CITATION.search(mathematical_source)
    candidates = (
        f"https://doi.org/{source['doi']}" if source.get("doi") else None,
        f"https://arxiv.org/abs/{source['arxiv']}" if source.get("arxiv") else None,
        source.get("paper_url"),
        source.get("proof_url") if source.get("problem_url") else None,
        source.get("problem_url"),
        location if location != upstream else None,
        f"https://doi.org/{cited_doi[1].rstrip('.')}" if cited_doi else None,
    )
    return next((str(value) for value in candidates if value), None)


def _sources(card: dict[str, Any], upstream: str) -> list[dict[str, Any]]:
    """Prefer explicit mathematical citations over upstream provenance."""
    source = card["source"]
    location = source.get("url")
    problem = source.get("problem_url")
    mathematical_source = source.get("mathematical_source") or ""
    citation = _mathematical_citation(source, upstream, mathematical_source)
    problem_title = f"Problem addressed by {card['title']}"
    title = source.get("title") or card["title"]
    if problem and citation == problem:
        title = problem_title
    evidence: dict[str, Any] = {"title": title}
    if not citation and not mathematical_source:
        return [
            evidence
            | {
                "id": upstream,
                "relationship": "other",
                "note": "The Lean Pool card cites the upstream formalization.",
            }
        ]
    evidence["relationship"] = "formalizes"
    if citation:
        evidence["id"] = citation
    if mathematical_source:
        evidence["note"] = mathematical_source
    elif (
        citation == location
        and location
        and _same_repository(location, source["github_repo"])
    ):
        evidence["note"] = "The manuscript is hosted in the upstream repository."
    if source.get("authors") and (not problem or citation != problem):
        evidence["authors"] = source["authors"]
    sources = [evidence]
    if problem and citation != problem:
        sources.append(
            {
                "title": problem_title,
                "id": problem,
                "relationship": "formalizes",
            }
        )
    return sources


def _earlier_formalizations(
    source: dict[str, Any],
) -> Iterator[tuple[str | None, str | None]]:
    for field in ("earlier_formalization", "shorter_earlier_formalization"):
        yield source.get(f"{field}_url"), source.get(f"{field}_note")
    prior = source.get("prior_formalization")
    if isinstance(prior, str):
        links = {link.rstrip(".,;:") for link in URL_IN_NOTE.findall(prior)}
        location = next(iter(links)) if len(links) == 1 else None
        yield location, prior
    if isinstance(prior, dict):
        notes = []
        if prior.get("authors"):
            notes.append("Credits: " + ", ".join(prior["authors"]) + ".")
        if prior.get("commit"):
            notes.append(f"Prior revision: {prior['commit']}.")
        if prior.get("note"):
            notes.append(prior["note"])
        yield prior.get("url"), " ".join(notes)


def _related_formalizations(
    source: dict[str, Any], upstream: str
) -> list[dict[str, Any]]:
    """Preserve imported, upstream, and separately credited developments."""
    imported = {"name": source["github_repo"], "id": upstream, "relationship": "adapts"}
    if source.get("commit"):
        imported["note"] = f"Source revision recorded on import: {source['commit']}."
    related = [imported]
    if source.get("upstream_url") and source["upstream_url"] != upstream:
        entry = {"id": source["upstream_url"], "relationship": "builds-on"}
        if source.get("upstream_commit"):
            entry["note"] = f"Upstream revision: {source['upstream_commit']}."
        related.append(entry)
    for location, note in _earlier_formalizations(source):
        if location:
            entry = {"id": location, "relationship": "other"}
            if note:
                entry["note"] = note
            related.append(entry)
        elif note:
            imported["note"] = " ".join(filter(None, (imported.get("note"), note)))
    return related


def _automation(card: dict[str, Any], credits: list[str]) -> dict[str, Any]:
    provenance = card["provenance"]
    notes = [PROVENANCE[provenance]]
    if credits:
        notes.append("Upstream automation credits: " + ", ".join(credits) + ".")
    if card.get("provenance_note"):
        notes.append(card["provenance_note"])
    return {
        "methods": [{"method": "manual" if provenance == "human" else "other"}],
        "notes": " ".join(notes),
    }


def _initial_metadata(card: dict[str, Any]) -> dict[str, Any]:
    upstream = _formalization_url(card)
    credits = [author for author in card["authors"] if AI_CREDIT.fullmatch(author)]
    authors = [author for author in card["authors"] if author not in credits]
    return {
        "version": VERSION,
        "project": {
            "name": card["title"],
            "description": card["summary"],
            "authors": authors or card["authors"],
            "license": card["license"],
        },
        "classification": {"msc2020": card["msc"]},
        "sources": _sources(card, upstream),
        "related_formalizations": _related_formalizations(card["source"], upstream),
        "status": {
            "sorry_count": 0,
            "sorry_in_definitions": 0,
            "main_results": [
                {"declaration": name} for name in _card_declarations(card)
            ],
        },
        "automation": _automation(card, credits),
        "review": {
            "status": f"Lean Pool: {card['status']}",
            "notes": "Status recorded in the Lean Pool project card.",
        },
    }


def _render(card: dict[str, Any]) -> str:
    schema_url = (
        "https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/"
        "99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json"
    )
    return f"# yaml-language-server: $schema={schema_url}\n" + yaml.safe_dump(
        _initial_metadata(card), allow_unicode=True, sort_keys=False
    )


def _initialize(path: Path, card: dict[str, Any]) -> None:
    """Publish a complete manifest without replacing a concurrently created one."""
    content = _render(card)
    with TemporaryDirectory(dir=path.parent) as temporary:
        staged = Path(temporary) / FILENAME
        staged.write_text(content, encoding="utf-8")
        try:
            path.hardlink_to(staged)
        except FileExistsError:
            pass


def _check_declarations(data: dict[str, Any], card: dict[str, Any]) -> Iterator[str]:
    entries = data.get("status", {}).get("main_results", [])
    declarations = Counter(entry.get("declaration") for entry in entries)
    if None in declarations:
        yield "every result must name a declaration"
        del declarations[None]
    expected = set(_card_declarations(card))
    missing = expected - declarations.keys()
    stale = declarations.keys() - expected
    duplicate = {name for name, count in declarations.items() if count > 1}
    for names, description in (
        (missing, "missing from the manifest"),
        (stale, "absent from the project card"),
        (duplicate, "duplicated in the manifest"),
    ):
        if names:
            yield f"{description}: {', '.join(sorted(names))}"


def _validate(
    path: Path, card: dict[str, Any], validator: Draft7Validator
) -> Iterator[str]:
    if path.parent.is_symlink() or path.is_symlink() or not path.is_file():
        yield f"{path}: missing regular {FILENAME}"
        return
    try:
        with path.open("rb") as stream:
            source = stream.read(MAX_BYTES + 1)
        if len(source) > MAX_BYTES:
            raise ValueError(f"{FILENAME} exceeds the {MAX_BYTES} byte limit")
        data = yaml.load(source.decode("utf-8"), Loader=_MetadataLoader)
        if isinstance(data, dict) and data.get("version", VERSION) != VERSION:
            raise ValueError(f"version must be {VERSION}")
        errors = list(validator.iter_errors(data))
        for error in errors:
            field = ".".join(map(str, error.absolute_path))
            yield f"{path}: {field + ': ' if field else ''}{error.message}"
        if not errors:
            for error in _check_declarations(data, card):
                yield f"{path}: status.main_results: {error}"
    except (
        KeyError,
        OSError,
        TypeError,
        ValueError,
        yaml.YAMLError,
        RecursionError,
    ) as error:
        yield f"{path}: {error}"


def check(root: Path, *, initialize: bool = False) -> tuple[int, list[str]]:
    """Check every project's metadata, optionally initializing missing files.

    Args:
        root: Repository root.
        initialize: Generate initial metadata for missing files from their cards.

    Returns:
        The number of projects checked and all validation errors.
    """
    validator = Draft7Validator(json.loads(SCHEMA.read_text(encoding="utf-8")))
    cards = load_document(root / LEGACY)["projects"]
    errors = []
    for card in cards:
        path = root / _metadata_path(card)
        if (
            initialize
            and path.parent.is_dir()
            and not path.parent.is_symlink()
            and not path.exists()
            and not path.is_symlink()
        ):
            try:
                _initialize(path, card)
            except (KeyError, OSError, TypeError, ValueError, yaml.YAMLError) as error:
                errors.append(f"{path}: cannot initialize {FILENAME}: {error}")
                continue
        errors.extend(_validate(path, card, validator))
    return len(cards), errors


def _manifest_path(root: Path, slug: str) -> Path:
    name = f"{slug}.yaml"
    if not CARD_NAME.fullmatch(name):
        raise ValueError(f"invalid project slug: {slug}")
    path = root / DIRECTORY / name
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"{path}: missing regular project card")
    card = combine({name: path.read_text(encoding="utf-8")})["projects"][0]
    return _metadata_path(card)


def main() -> None:
    """Check formalization metadata from the command line."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--initialize", action="store_true", help="Create missing metadata from cards"
    )
    mode.add_argument(
        "--manifest-path", metavar="SLUG", help="Print the manifest path for a project"
    )
    arguments = parser.parse_args()
    if arguments.manifest_path is not None:
        try:
            print(_manifest_path(arguments.repo, arguments.manifest_path).as_posix())
        except (KeyError, OSError, TypeError, ValueError, yaml.YAMLError) as error:
            raise SystemExit(str(error)) from error
        return
    count, errors = check(arguments.repo, initialize=arguments.initialize)
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Validated {count} project formalization files")


if __name__ == "__main__":
    main()
