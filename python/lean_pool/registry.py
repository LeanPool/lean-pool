"""Read per-project cards consistently, including historical monolithic registries."""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

import yaml

DIRECTORY = "LeanPool/projects"
LEGACY = "LeanPool/projects.yml"
CARD_NAME = re.compile(r"[A-Za-z0-9_-]+\.yaml\Z")
OBJECT_ID = re.compile(r"[0-9a-f]{40}(?:[0-9a-f]{24})?\Z")
# The cards' names and object ids, without their text: one small response
# however many cards there are.
CARD_INDEX_QUERY = """
query($owner:String!,$name:String!,$expression:String!) {
  repository(owner:$owner,name:$name) {
    object(expression:$expression) {
      ... on Tree {entries {name type mode oid}}
    }
  }
}
"""
# One request for the text of every card took two to four seconds at 502 cards
# (1.3 MB), and GitHub answered it with HTTP 502 in two advisory runs in two
# days (December 7 and 8, 2026). The answer grows with the pool; these do not.
CARDS_PER_REQUEST = 100
REQUEST_ATTEMPTS = 3
REQUEST_PAUSE_SECONDS = 3


class RemoteRegistryError(ValueError):
    """GitHub did not return the registry; its cards are not known to be at fault."""


def card_path(path: str) -> bool:
    """Recognize a single card, excluding nested or arbitrary registry files."""
    parent, _, name = path.rpartition("/")
    return parent == DIRECTORY and CARD_NAME.fullmatch(name) is not None


def combine(cards: dict[str, str]) -> dict[str, Any]:
    """Validate the file container and preserve all fields for existing validators."""
    projects = []
    for name, text in sorted(cards.items()):
        if not CARD_NAME.fullmatch(name):
            raise ValueError(f"unexpected registry file: {name}")
        data = yaml.load(text, Loader=_UniqueLoader)
        if not isinstance(data, dict):
            raise ValueError(f"{name}: project card must contain a mapping")
        if data.get("slug") != name.removesuffix(".yaml"):
            raise ValueError(f"{name}: filename must match the project slug")
        projects.append(data)
    if not projects:
        raise ValueError("project registry contains no cards")
    return {"projects": projects}


def load_document(path: Path) -> Any:
    """Read a registry directory or an old file, rejecting ambiguous mixed layouts."""
    directory = path
    if not path.is_dir() and path.name == "projects.yml":
        directory = path.parent / "projects"
    if directory.is_dir():
        if directory.is_symlink():
            raise ValueError("registry directory must not be a symbolic link")
        if (
            directory.name == "projects"
            and (directory.parent / "projects.yml").exists()
        ):
            raise ValueError("both registry directory and legacy registry exist")
        entries = list(directory.iterdir())
        if any(p.is_symlink() or not p.is_file() for p in entries):
            raise ValueError("registry must contain ordinary project card files only")
        return combine({p.name: p.read_text() for p in entries})
    if not path.is_file():
        raise FileNotFoundError(path)
    return yaml.safe_load(path.read_text()) or {}


def read_revision(root: Path, revision: str) -> dict[str, Any]:
    """Read cards from immutable Git objects without checking out a branch."""

    def git(*arguments: str) -> str:
        return subprocess.check_output(["git", *arguments], cwd=root, text=True)

    entries = git("ls-tree", "-r", revision, "--", DIRECTORY).splitlines()
    paths = []
    for entry in entries:
        metadata, name = entry.split("\t", 1)
        if metadata.split()[:2] != ["100644", "blob"] or not card_path(name):
            raise ValueError("unexpected registry path or file type")
        paths.append(name)
    if paths:
        if (
            subprocess.run(
                ["git", "cat-file", "-e", f"{revision}:{LEGACY}"],
                cwd=root,
                capture_output=True,
                check=False,
            ).returncode
            == 0
        ):
            raise ValueError("both registry layouts exist at revision")
        if not all(card_path(path) for path in paths):
            raise ValueError("unexpected registry path")
        return combine(
            {Path(path).name: git("show", f"{revision}:{path}") for path in paths}
        )
    return yaml.safe_load(git("show", f"{revision}:{LEGACY}")) or {}


def remote_text(
    repository: str, revision: str, fetch: Callable[[str, str, str], str | None]
) -> str | None:
    """Assemble remote cards for readers that compare complete YAML documents."""
    legacy = fetch(repository, LEGACY, revision)
    if legacy is not None:
        return legacy
    return yaml.safe_dump(combine(remote_cards(repository, revision)), sort_keys=False)


def remote_cards(repository: str, revision: str) -> dict[str, str]:
    """Read every card's text at one revision in a bounded number of requests.

    The index names each card's object id at that revision, and an object id
    names fixed content, so the texts read afterwards are one snapshot.
    """
    owner, name = repository.split("/", 1)
    index = _request(
        CARD_INDEX_QUERY,
        _card_index,
        owner=owner,
        name=name,
        expression=f"{revision}:{DIRECTORY}",
    )
    # One name is enough to say which card an object's text belongs to.
    names = {identifier: card for card, identifier in reversed(index.items())}
    identifiers = sorted(names)
    texts: dict[str, str] = {}
    for start in range(0, len(identifiers), CARDS_PER_REQUEST):
        chunk = identifiers[start : start + CARDS_PER_REQUEST]
        texts.update(
            _request(
                _text_query(chunk),
                lambda answer, chunk=chunk: _card_texts(answer, chunk, names),
                owner=owner,
                name=name,
            )
        )
    return {card: texts[identifier] for card, identifier in index.items()}


def _request[Answer](
    query: str, read: Callable[[Any], Answer], **variables: str
) -> Answer:
    """Ask GitHub, and ask again while it fails or its answer is incomplete.

    ``read`` checks the answer inside the loop: GitHub's 502 answers, and an
    answer that lacks an object the next one supplies, pass on a retry. What
    ``read`` finds wrong with the cards themselves is raised at once.
    """
    command = ["gh", "api", "graphql", "-f", f"query={query}"]
    for key, value in variables.items():
        command += ["-f", f"{key}={value}"]
    for attempt in range(1, REQUEST_ATTEMPTS + 1):
        try:
            raw = subprocess.check_output(command, text=True, timeout=60)
            return read(json.loads(raw))
        except (
            subprocess.SubprocessError,
            json.JSONDecodeError,
            RemoteRegistryError,
        ) as error:
            if attempt < REQUEST_ATTEMPTS:
                time.sleep(REQUEST_PAUSE_SECONDS * attempt)
            elif isinstance(error, json.JSONDecodeError):
                # An answer that is not JSON says nothing about the cards.
                raise RemoteRegistryError("GitHub's answer is unreadable") from error
            else:
                raise
    raise AssertionError("unreachable")


def _text_query(identifiers: list[str]) -> str:
    """Ask for the text of the named objects, one alias for each."""
    if not all(OBJECT_ID.fullmatch(identifier) for identifier in identifiers):
        raise RemoteRegistryError("invalid object id in the remote registry")
    objects = "\n".join(
        f'    card{position}: object(oid: "{identifier}") '
        "{... on Blob {text isTruncated isBinary}}"
        for position, identifier in enumerate(identifiers)
    )
    return (
        "query($owner:String!,$name:String!) {\n"
        "  repository(owner:$owner,name:$name) {\n"
        f"{objects}\n"
        "  }\n"
        "}\n"
    )


def _answered_repository(response: Any) -> dict:
    """Return the repository part of an answer that has one and reports no error."""
    data = response.get("data") if isinstance(response, dict) else None
    repository = data.get("repository") if isinstance(data, dict) else None
    if not isinstance(repository, dict) or response.get("errors"):
        raise RemoteRegistryError("GitHub registry is unavailable")
    return repository


def _card_index(response: Any) -> dict[str, str]:
    """Read a complete one-level registry listing, rejecting anything but cards."""
    tree = _answered_repository(response).get("object")
    entries = tree.get("entries") if isinstance(tree, dict) else None
    if not isinstance(entries, list):
        raise RemoteRegistryError("GitHub registry tree is unavailable")
    index: dict[str, str] = {}
    for item in entries:
        name = item.get("name") if isinstance(item, dict) else None
        if (
            not isinstance(name, str)
            or not isinstance(item.get("mode"), int)
            or not isinstance(item.get("type"), str)
        ):
            raise RemoteRegistryError("GitHub registry tree is incomplete")
        if (
            item["mode"] != 0o100644
            or item["type"] != "blob"
            or not CARD_NAME.fullmatch(name)
            or name in index
        ):
            raise ValueError(f"invalid or incomplete remote project card: {name}")
        identifier = item.get("oid")
        if not isinstance(identifier, str) or not OBJECT_ID.fullmatch(identifier):
            raise RemoteRegistryError(f"GitHub named no object for {name}")
        index[name] = identifier
    return index


def _card_texts(
    response: Any, identifiers: list[str], names: dict[str, str]
) -> dict[str, str]:
    """Read the requested texts.

    A card that GitHub says is binary or truncated is the card's fault. Text
    that is merely absent from the answer is GitHub's.
    """
    repository = _answered_repository(response)
    texts: dict[str, str] = {}
    for position, identifier in enumerate(identifiers):
        card = names.get(identifier, identifier)
        blob = repository.get(f"card{position}")
        if not isinstance(blob, dict):
            raise RemoteRegistryError(f"GitHub returned no object for {card}")
        if blob.get("isTruncated") is True or blob.get("isBinary") is True:
            raise ValueError(f"invalid or incomplete remote project card: {card}")
        if (
            blob.get("isTruncated") is not False
            or blob.get("isBinary") is not False
            or not isinstance(blob.get("text"), str)
        ):
            raise RemoteRegistryError(f"GitHub returned no text for {card}")
        texts[identifier] = blob["text"]
    return texts


class _UniqueLoader(yaml.SafeLoader):
    """Reject repeated field names instead of silently losing card metadata."""

    def construct_mapping(self, node: Any, deep: bool = False) -> dict:
        result = {}
        for key_node, value_node in node.value:
            key = self.construct_object(key_node, deep=deep)
            try:
                repeated = key in result
            except TypeError as error:
                # As PyYAML's own loader reports it, instead of a bare TypeError.
                raise yaml.constructor.ConstructorError(
                    "while constructing a mapping",
                    node.start_mark,
                    "found unhashable key",
                    key_node.start_mark,
                ) from error
            if repeated:
                raise ValueError(f"duplicate YAML field: {key}")
            result[key] = self.construct_object(value_node, deep=deep)
        return result


def main() -> None:
    """Expose the same complete registry to shell importers and inspection tools."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--sources", action="store_true")
    arguments = parser.parse_args()
    document = load_document(arguments.repo / LEGACY)
    if arguments.sources:
        for card in document.get("projects", []):
            source = card.get("source", {}).get("github_repo")
            if source:
                print(source)
    else:
        print(yaml.safe_dump(document, sort_keys=False), end="")


if __name__ == "__main__":
    main()
