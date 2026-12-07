"""Initialize and validate per-project formalization.yaml metadata."""

from __future__ import annotations

import argparse
import json
import re
from collections.abc import Iterator
from pathlib import Path
from typing import Any
from urllib.parse import urlsplit

import yaml
from jsonschema import Draft7Validator
from yaml.events import AliasEvent

from lean_pool.registry import LEGACY, _UniqueLoader, load_document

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


class _MetadataLoader(_UniqueLoader):
    """Keep metadata tree-shaped for JSON Schema validation."""

    def compose_node(self, parent: Any, index: Any) -> Any:
        """Reject aliases and preserve the registry loader's duplicate-key check."""
        if self.check_event(AliasEvent):
            raise ValueError("YAML aliases are not supported in formalization metadata")
        return super().compose_node(parent, index)


def _project_files(root: Path) -> Iterator[tuple[Path, dict[str, Any]]]:
    """Use the registered project root even when the entry module is deeper."""
    for card in load_document(root / LEGACY)["projects"]:
        components = card["entry_module"].split(".")
        if len(components) < 2 or components[0] != "LeanPool":
            raise ValueError(f"{card['slug']}: invalid LeanPool project entry module")
        directory = root / "LeanPool" / components[1]
        yield directory / FILENAME, card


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


def _source(card: dict[str, Any]) -> tuple[dict[str, Any], str]:
    """Separate a mathematical citation from the imported repository."""
    source = card["source"]
    repository = f"https://github.com/{source['github_repo']}"
    location = source.get("url")
    upstream_location = (
        location
        if location and _same_repository(location, source["github_repo"])
        else None
    )
    citation = next(
        (
            str(value)
            for value in (
                f"https://doi.org/{source['doi']}" if source.get("doi") else None,
                f"https://arxiv.org/abs/{source['arxiv']}"
                if source.get("arxiv")
                else None,
                location if not upstream_location else None,
            )
            if value
        ),
        None,
    )
    evidence: dict[str, Any] = {"title": source.get("title") or card["title"]}
    if citation:
        evidence.update(id=citation, relationship="formalizes")
        if source.get("authors"):
            evidence["authors"] = source["authors"]
    else:
        evidence.update(
            id=upstream_location or repository,
            relationship="other",
            note="The Lean Pool card cites the upstream formalization.",
        )
    return evidence, repository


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
    evidence, repository = _source(card)
    credits = [author for author in card["authors"] if AI_CREDIT.fullmatch(author)]
    authors = [author for author in card["authors"] if author not in credits]
    source = card["source"]
    upstream = {
        "name": source["github_repo"],
        "id": repository,
        "relationship": "adapts",
    }
    if source.get("commit"):
        upstream["note"] = f"Source revision recorded on import: {source['commit']}."
    return {
        "version": VERSION,
        "project": {
            "name": card["title"],
            "description": card["summary"],
            "authors": authors or card["authors"],
            "license": card["license"],
        },
        "classification": {"msc2020": card["msc"]},
        "sources": [evidence],
        "related_formalizations": [upstream],
        "status": {
            "sorry_count": 0,
            "sorry_in_definitions": 0,
            "main_results": [
                {"declaration": name}
                for name in dict.fromkeys(
                    card["main_declarations"]
                    + [result["declaration"] for result in card["main_results"]]
                )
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


def _validate(path: Path, validator: Draft7Validator) -> Iterator[str]:
    if path.is_symlink() or not path.is_file():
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
        for error in validator.iter_errors(data):
            field = ".".join(map(str, error.absolute_path))
            yield f"{path}: {field + ': ' if field else ''}{error.message}"
    except (OSError, TypeError, ValueError, yaml.YAMLError, RecursionError) as error:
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
    files = list(_project_files(root))
    errors = []
    for path, card in files:
        if (
            initialize
            and path.parent.is_dir()
            and not path.exists()
            and not path.is_symlink()
        ):
            with path.open("x", encoding="utf-8") as stream:
                stream.write(_render(card))
        errors.extend(_validate(path, validator))
    return len(files), errors


def main() -> None:
    """Check formalization metadata from the command line."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument(
        "--initialize", action="store_true", help="Create missing metadata from cards"
    )
    arguments = parser.parse_args()
    count, errors = check(arguments.repo, initialize=arguments.initialize)
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Validated {count} project formalization files")


if __name__ == "__main__":
    main()
