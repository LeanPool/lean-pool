"""Identify reusable Lean builds and bound saved main-branch cache copies."""

from __future__ import annotations

import argparse
import hashlib
import json
import logging
import re
import subprocess
import tomllib
from datetime import UTC, datetime, timedelta
from pathlib import Path
from typing import Any

LOGGER = logging.getLogger(__name__)
# A restore that resolved its key just before a replacement appeared is still
# downloading the previous copy; the pool build takes several minutes to fetch.
REPLACEMENT_SETTLING = timedelta(minutes=30)
CACHE_PREFIXES = (
    "LeanPoolBuild-v2-",
    "LeanDependencies-v1-",
    "LeanValidation-v1-",
    "DocsInfo-v3-",
    "DocsInfoMathlib-v3-",
    "DocsState-v1-",
    "Exposition-v1-",
)
# The pool build's format before December 29, 2026. It belongs to the family of
# the format that replaced it, so the first settled image retires the archives.
REPLACED_PREFIXES = {"LeanPoolBuild-v1-": "LeanPoolBuild-v2-"}
# These entries hold the number of an artifact that has the entry's own key as
# its name. It is the file that a job downloads, so both are deleted together.
ARTIFACT_PREFIX = "LeanPoolBuild-v2-"


# Lake reports elaboration without a facet and code generation with a module
# facet. Library and executable link jobs have different facets.
BUILT_MODULE = re.compile(
    r"^\S+ \[\d+/\d+\] Built ([^\s:]+)(?::(?:irArts|c\.o|bc\.o))?(?=\s|$)"
)


def local_roots(root: Path) -> set[str]:
    """Name the first component of every module this repository's package owns."""
    package = tomllib.loads((root / "lakefile.toml").read_text())
    roots: set[str] = set()
    for library in package.get("lean_lib", []):
        roots.update(library.get("roots") or [library["name"]])
    for executable in package.get("lean_exe", []):
        roots.add(executable.get("root") or executable["name"])
    return {name.split(".")[0] for name in roots}


def compiled_dependency_modules(log: str, local: set[str]) -> int:
    """Count the modules of other packages that a Lake build log compiled.

    The dependency cache holds what the pool imported when it was saved. A
    module compiled here is one that the cache lacks, and that every job
    compiles again until the cache is replaced.
    """
    compiled = set()
    for line in log.splitlines():
        match = BUILT_MODULE.match(line)
        if match and match.group(1).split(".")[0] not in local:
            compiled.add(match.group(1))
    return len(compiled)


def build_revision(root: Path, reference: str = "HEAD") -> str:
    """Identify tracked Lean sources and build scripts independently of commit IDs."""
    sources = subprocess.check_output(
        [
            "git",
            "ls-tree",
            "-r",
            "-z",
            reference,
            "--",
            "LeanPool",
            "LeanPool.lean",
            "scripts/ProjectIndexes.lean",
        ],
        cwd=root,
    )
    sources = b"\0".join(
        entry
        for entry in sources.split(b"\0")
        if entry.rsplit(b"\t", 1)[-1].endswith(b".lean")
    )
    if not sources:
        raise ValueError("no Lean build sources found")
    return hashlib.sha256(sources).hexdigest()


def cache_family(key: str) -> str:
    """Limit retention to one known cache kind on one runner operating system."""
    for prefix in (*CACHE_PREFIXES, *REPLACED_PREFIXES):
        if key.startswith(prefix):
            operating_system, separator, identity = key[len(prefix) :].partition("-")
            if operating_system and separator and identity:
                current = REPLACED_PREFIXES.get(prefix, prefix)
                return current + operating_system + "-"
    raise ValueError(f"unsupported cache key: {key}")


def obsolete_caches(caches: list[dict[str, Any]], key: str) -> list[int]:
    """Prune old copies only after the replacement is visible on main."""
    cache_family(key)
    replacements = [
        cache
        for cache in caches
        if cache.get("ref") == "refs/heads/main" and cache.get("key") == key
    ]
    if not replacements:
        return []
    replacement = max(replacements, key=lambda cache: cache.get("created_at", ""))
    return _obsolete_before(caches, replacement)


def _obsolete_before(
    caches: list[dict[str, Any]], replacement: dict[str, Any]
) -> list[int]:
    family = cache_family(replacement["key"])
    replaced = tuple(
        old + family.removeprefix(new)
        for old, new in REPLACED_PREFIXES.items()
        if family.startswith(new)
    )
    created = replacement.get("created_at", "")
    return sorted(
        cache["id"]
        for cache in caches
        if cache.get("ref") == "refs/heads/main"
        and isinstance(cache.get("key"), str)
        and cache["key"].startswith((family, *replaced))
        and cache["id"] != replacement["id"]
        and (not created or cache.get("created_at", "") < created)
    )


def _created(cache: dict[str, Any]) -> datetime | None:
    """Read a creation time that can be ordered against any other."""
    try:
        created = datetime.fromisoformat(cache["created_at"])
    except (KeyError, TypeError, ValueError):
        return None
    return created if created.tzinfo is not None else None


def _complete_main_families(
    caches: list[dict[str, Any]],
) -> dict[str, list[tuple[datetime, int]]]:
    families: dict[str, list[tuple[datetime, int]]] = {}
    for cache in caches:
        created = _created(cache)
        size = cache.get("size_in_bytes")
        if (
            cache.get("ref") != "refs/heads/main"
            or created is None
            or not isinstance(size, int)
            or size <= 0
            or not isinstance(cache.get("key"), str)
        ):
            continue
        try:
            family = cache_family(cache["key"])
        except ValueError:
            continue
        families.setdefault(family, []).append((created, cache["id"]))
    return families


def obsolete_main_caches(
    caches: list[dict[str, Any]], settled_before: datetime | None = None
) -> list[int]:
    """Retain the newest completed main record per family/OS across cache versions.

    With ``settled_before``, only a record created by then counts as a
    replacement, so every newer record and that replacement are retained. A
    record without a readable creation time is neither a replacement nor removed.
    """
    obsolete: set[int] = set()
    for records in _complete_main_families(caches).values():
        settled = [
            created
            for created, _ in records
            if settled_before is None or created <= settled_before
        ]
        if settled:
            replacement = max(settled)
            obsolete.update(
                identifier for created, identifier in records if created < replacement
            )
    return sorted(obsolete)


def prune_cache(
    repository: str, key: str | None = None, now: datetime | None = None
) -> None:
    """Remove older main caches after a specific or the newest settled replacement."""
    if key is not None:
        cache_family(key)
    caches = _listed(
        f"repos/{repository}/actions/caches?per_page=100", "actions_caches"
    )
    settled_before = (now or datetime.now(UTC)) - REPLACEMENT_SETTLING
    obsolete = (
        obsolete_caches(caches, key)
        if key is not None
        else obsolete_main_caches(caches, settled_before)
    )
    for identifier in obsolete:
        _delete(f"repos/{repository}/actions/caches/{identifier}")
        LOGGER.info("Removed obsolete main cache %s", identifier)
    retained = {cache["key"] for cache in caches if cache["id"] not in obsolete}
    removed = {cache["key"] for cache in caches if cache["id"] in obsolete}
    for name in sorted(removed - retained):
        if name.startswith(ARTIFACT_PREFIX):
            _delete_artifacts(repository, name)


def _delete_artifacts(repository: str, name: str) -> None:
    """Delete every artifact with a name, which reruns can give to several."""
    query = f"repos/{repository}/actions/artifacts?per_page=100&name={name}"
    for artifact in _listed(query, "artifacts"):
        _delete(f"repos/{repository}/actions/artifacts/{artifact['id']}")
        LOGGER.info("Removed artifact %s of %s", artifact["id"], name)


def _listed(path: str, field: str) -> list[dict[str, Any]]:
    """Read every page of a GitHub listing."""
    pages = json.loads(
        subprocess.check_output(
            ["gh", "api", "--paginate", "--slurp", path], text=True, timeout=60
        )
    )
    return [entry for page in pages for entry in page[field]]


def _delete(path: str) -> None:
    subprocess.run(["gh", "api", "--method", "DELETE", path], check=True, timeout=60)


def main() -> None:
    """Print a build identity, count compiled dependencies or prune main caches."""
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    revision = commands.add_parser("revision")
    revision.add_argument("--ref", default="HEAD")
    prune = commands.add_parser("prune")
    prune.add_argument("--repository", required=True)
    prune.add_argument(
        "--key", help="Replacement key; omit to prune all known families"
    )
    dependency_builds = commands.add_parser("dependency-builds")
    dependency_builds.add_argument("--log", type=Path, required=True)
    arguments = parser.parse_args()
    logging.basicConfig(level=logging.INFO, format="cache: %(message)s")
    if arguments.command == "revision":
        print(build_revision(Path.cwd(), arguments.ref))
    elif arguments.command == "dependency-builds":
        compiled = compiled_dependency_modules(
            arguments.log.read_text(errors="replace"), local_roots(Path.cwd())
        )
        # Step outputs: the saved dependencies are outdated when any is missing.
        print(f"compiled={compiled}")
        print(f"outdated={str(compiled > 0).lower()}")
    else:
        prune_cache(arguments.repository, arguments.key)


if __name__ == "__main__":
    main()
