"""Reuse successful project validation after compiling the current checkout.

CI restores receipts from main or earlier runs of the same PR. Every receipt
covers module inventories, transitive local imports, dependency pins, and code.
Static repository invariants and text style lint still run on every checkout.

Build shards can validate their own projects in parallel
(``lean_pool.shard_validation``) and hand their pass receipts to the assembling
job (``merge``). That job still recomputes every fingerprint and runs whatever a
shard did not pass, so it alone decides.

Missed quality audits run as concurrent Lean processes; receipts and reported
errors keep the sequential check order.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import logging
import os
import subprocess
import time
from collections.abc import Callable, Sequence
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from dataclasses import dataclass
from functools import partial
from pathlib import Path
from typing import Any

from lean_pool.indexes import is_challenge_source

LOGGER = logging.getLogger(__name__)
# Files that decide a check's verdict besides the sources it covers. The CI
# workflow is not one: it only starts the commands below, and a test keeps it
# from setting anything that they read.
SHARED_INPUTS = (
    "lean-toolchain",
    "lake-manifest.json",
    "lakefile.toml",
    "lakefile.lean",
    "scripts/ci/LeanPoolLinters.lean",
    "python/lean_pool/validation_cache.py",
    "python/lean_pool/shard_validation.py",
    "python/pyproject.toml",
    "python/uv.lock",
)
LINT_INPUTS = ("scripts/nolints.json", "scripts/ci/lint-project.lean")
QUALITY_INPUTS = (
    "scripts/nolints-style.txt",
    "python/lean_pool/quality.py",
    "python/lean_pool/registry.py",
    "python/lean_pool/indexes.py",
)
GLOBAL_INPUTS = SHARED_INPUTS + LINT_INPUTS + QUALITY_INPUTS
# Statement elaboration can run imported macros and instances.
COMPILED_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
# Fewer modules than this are read before worker processes would have started.
PARALLEL_READ_MODULES = 500
WORKERS_VARIABLE = "LEAN_POOL_VALIDATION_WORKERS"
# Quality audits are single-threaded Lean processes with about 1 GB of private
# memory; imported .olean files are memory-mapped and shared between processes.
DEFAULT_WORKERS = 4
# Batteries' `lintCore` already runs one task per linter and declaration, so one
# lint process saturates the runner: concurrent units only made each one slower.
LINT_WORKERS = 1


def validation_workers() -> int:
    """Return the number of concurrent Lean check processes to run."""
    configured = os.environ.get(WORKERS_VARIABLE)
    if configured:
        workers = int(configured)
        if workers < 1:
            raise ValueError(f"{WORKERS_VARIABLE} must be positive: {configured}")
        return workers
    return max(1, min(DEFAULT_WORKERS, os.cpu_count() or 1))


def run_ordered[T](tasks: Sequence[Callable[[], T]], workers: int) -> list[T]:
    """Run independent tasks concurrently and return their results in task order.

    The first task in order that raises re-raises here, after unstarted tasks are
    cancelled and running ones finish, exactly as a sequential loop would.
    """
    if workers <= 1 or len(tasks) <= 1:
        return [task() for task in tasks]
    with ThreadPoolExecutor(max_workers=workers) as executor:
        futures = [executor.submit(task) for task in tasks]
        try:
            return [future.result() for future in futures]
        except BaseException:
            for future in futures:
                future.cancel()
            raise


@dataclass(frozen=True)
class Check[T]:
    """One cacheable validation of a module group."""

    kind: str
    modules: list[str]
    validate: Callable[[], list[T]]
    metadata: Any = None


def checker_inputs(kind: str | None) -> tuple[str, ...]:
    """Track each check's implementation; unknown checks retain every input."""
    if kind == "challenge":
        return SHARED_INPUTS + (
            "python/lean_pool/challenges.py",
            "python/lean_pool/registry.py",
            "scripts/ci/CheckChallengePair.lean",
            "scripts/ci/LeanPoolLinters/Challenge.lean",
        )
    if kind == "lint":
        return SHARED_INPUTS + LINT_INPUTS
    if kind in {"axioms", "backdoors", "declarations", "messages"}:
        return SHARED_INPUTS + QUALITY_INPUTS
    return GLOBAL_INPUTS


def checker_digest(root: Path, kind: str | None = None) -> str:
    """Hash one check's own inputs, without the sources it covers.

    Every receipt records it, so a run can tell which receipts an edited checker
    has voided before the pool is built. The fingerprint alone decides reuse.
    """
    inputs = {name: _file_digest(root / name) for name in checker_inputs(kind)}
    return hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()


def unvalidated_units(root: Path, receipts: dict[str, dict[str, Any]]) -> set[str]:
    """The pool units without a lint or audit pass from the current checkers.

    A unit counts as validated even if its sources changed since: those are in
    the diff of the run that asks.
    """
    current = {kind: checker_digest(root, kind) for kind in ("lint", "axioms")}
    return {
        unit_name(modules[0])
        for modules in pool_units(root)
        if any(
            receipts.get(f"{kind}:{modules[0]}", {}).get("checker") != digest
            for kind, digest in current.items()
        )
    }


def unit_name(module: str) -> str:
    """The pool unit that owns a module; the root index is its own unit."""
    parts = module.split(".")
    return parts[1] if len(parts) > 1 else "__root__"


def pool_units(root: Path) -> list[list[str]]:
    """Partition every pool source, including the root and unregistered modules."""
    units: dict[str, list[str]] = {}
    for path in sorted((root / "LeanPool").rglob("*.lean")):
        if is_challenge_source(path.relative_to(root)):
            continue
        relative = path.relative_to(root).with_suffix("")
        unit = relative.parts[1]
        units.setdefault(unit, []).append(".".join(relative.parts))
    if (root / "LeanPool.lean").exists():
        units["__root__"] = ["LeanPool"]
    return [sorted(modules) for _, modules in sorted(units.items())]


def _module_sources(
    root: Path,
    module: str,
    imported_sources: dict[str, Path | None],
    *,
    discovered_sources: set[Path] | None = None,
) -> set[Path]:
    setup = root / (".lake/build/ir/" + module.replace(".", "/") + ".setup.json")
    inventory = json.loads(setup.read_text())
    if inventory["name"] != module or not isinstance(inventory["importArts"], dict):
        raise ValueError("invalid compiler inventory")
    paths = {root / (module.replace(".", "/") + ".lean")}
    for imported in inventory["importArts"]:
        if imported not in imported_sources:
            path = root / (imported.replace(".", "/") + ".lean")
            imported_sources[imported] = path if path.is_file() else None
        path = imported_sources[imported]
        if path is not None:
            paths.add(path)
            # Keep discoveries even if a later import makes this inventory fail.
            if discovered_sources is not None:
                discovered_sources.add(path)
        elif imported.split(".")[0] == "LeanPool":
            raise ValueError(f"missing imported source: {imported}")
    return paths


def source_inventory(
    root: Path,
    modules: list[str],
    *,
    inventories: dict[str, set[Path]] | None = None,
    imported_sources: dict[str, Path | None] | None = None,
) -> set[Path]:
    """Use every module's compiler inventory; fall back to all local Lean sources."""
    paths = {root / (module.replace(".", "/") + ".lean") for module in modules}
    inventories = {} if inventories is None else inventories
    imported_sources = {} if imported_sources is None else imported_sources
    try:
        for module in modules:
            if module not in inventories:
                inventories[module] = _module_sources(
                    root, module, imported_sources, discovered_sources=paths
                )
            paths.update(inventories[module])
    except (OSError, ValueError, KeyError, TypeError):
        LOGGER.warning(
            "%s: missing import inventory; hashing all local sources", modules[0]
        )
        paths.update((root / "LeanPool").rglob("*.lean"))
        index = root / "LeanPool.lean"
        if index.exists():
            paths.add(index)
    return paths


def _complete_inventory(root: Path, modules: tuple[str, ...]) -> set[Path] | None:
    """Read a group's inventories in a worker; ``None`` leaves it to the fallback."""
    imported_sources: dict[str, Path | None] = {}
    paths: set[Path] = set()
    try:
        for module in modules:
            paths |= _module_sources(root, module, imported_sources)
    except (OSError, ValueError, KeyError, TypeError):
        return None
    return paths


def _challenge_compiled_modules(root: Path, sources: set[Path]) -> set[str]:
    """Bind pair receipts to the compiled local modules Lean can load."""
    modules = {"LeanPoolLinters/Challenge"}
    for path in sources:
        relative = path.relative_to(root)
        if relative.parts[0] == "LeanPool" and path.suffix == ".lean":
            modules.add(relative.as_posix().removesuffix(".lean"))
    return modules


def _file_digest(path: Path) -> str:
    if not path.is_file():
        return "missing"
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _compiled_digest(root: Path, module: str) -> str:
    """Identify one module's compiled files by the bytes that Lean can load."""
    compiled = f"{root}/.lake/build/lib/lean/{module}"
    digests = [_file_digest(Path(compiled + suffix)) for suffix in COMPILED_SUFFIXES]
    return hashlib.sha256("\n".join(digests).encode()).hexdigest()


def read_receipts(path: Path) -> dict[str, dict[str, Any]]:
    """Read a receipts file; a missing or corrupt one holds no receipts."""
    try:
        data = json.loads(path.read_text())
        if data["version"] == 1 and isinstance(data["receipts"], dict):
            receipts = {}
            for key, receipt in data["receipts"].items():
                kind, _, module = key.partition(":")
                if kind and module.split(":")[0] and isinstance(receipt, dict):
                    receipts[key] = receipt
            return receipts
    except (OSError, ValueError, KeyError, TypeError):
        pass
    return {}


def write_receipts(directory: Path, receipts: dict[str, dict[str, Any]]) -> None:
    """Publish a receipts file atomically."""
    directory.mkdir(parents=True, exist_ok=True)
    temporary = directory / "passes.tmp"
    temporary.write_text(json.dumps({"version": 1, "receipts": receipts}) + "\n")
    temporary.replace(directory / "passes.json")


class ValidationCache:
    """Store pass receipts only, with content fingerprints and atomic publication."""

    def __init__(
        self,
        root: Path,
        directory: Path,
        *,
        refresh: bool = False,
        fallback: Path | None = None,
        units: frozenset[str] | None = None,
        workers: int | None = None,
    ) -> None:
        """Load optional receipts; a missing or corrupt cache is a cold run.

        With ``units``, checks of every other unit are skipped without a receipt.
        A fallback preserves candidates from before artifact recovery.
        """
        self.root = root
        self.directory = directory
        self.refresh = refresh
        self.units = units
        self.workers = validation_workers() if workers is None else workers
        self.digests: dict[Path, str] = {}
        self.compiled_digests: dict[str, str] = {}
        self.checker_digests: dict[str, str] = {}
        # Compilation finishes before validation; reuse inventories and path
        # lookups only within this immutable checkout, never across CI runs.
        self.group_sources: dict[tuple[str, ...], set[Path]] = {}
        self.inventories: dict[str, set[Path]] = {}
        self.imported_sources: dict[str, Path | None] = {}
        self.fingerprint_inputs: dict[
            tuple[tuple[str, ...], tuple[str, ...]], dict[str, str]
        ] = {}
        self.receipts: dict[str, dict[str, Any]] = {}
        self.used: dict[str, dict[str, Any]] = {}
        self.hits = 0
        self.misses = 0
        self.receipts = read_receipts(directory / "passes.json")
        self.fallback_receipts = read_receipts(fallback) if fallback is not None else {}

    def fingerprint(
        self, modules: list[str], metadata: Any = None, *, kind: str | None = None
    ) -> str:
        """Hash all checked inputs, retaining missing optional files in the key."""
        global_inputs = checker_inputs(kind)
        key = (tuple(modules), global_inputs)
        if key not in self.fingerprint_inputs:
            self.fingerprint_inputs[key] = self._fingerprint_inputs(
                modules, global_inputs, compiled=kind == "challenge"
            )
        payload = {
            "inputs": self.fingerprint_inputs[key],
            "modules": modules,
            "metadata": metadata,
        }
        return hashlib.sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()

    def _fingerprint_inputs(
        self, modules: list[str], global_inputs: tuple[str, ...], *, compiled: bool
    ) -> dict[str, str]:
        sources = self.group_sources.get(tuple(modules))
        if sources is None:
            sources = source_inventory(
                self.root,
                modules,
                inventories=self.inventories,
                imported_sources=self.imported_sources,
            )
        inputs = {}
        for path in sources | {self.root / name for name in global_inputs}:
            if path not in self.digests:
                self.digests[path] = _file_digest(path)
            inputs[path.relative_to(self.root).as_posix()] = self.digests[path]
        if compiled:
            for module in _challenge_compiled_modules(self.root, sources):
                if module not in self.compiled_digests:
                    self.compiled_digests[module] = _compiled_digest(self.root, module)
                inputs[f"compiled:{module}"] = self.compiled_digests[module]
        return inputs

    def _read_inputs(self, checks: Sequence[Check[Any]]) -> None:
        """Read the inputs of many checks up front, on every core.

        This only fills the caches that ``fingerprint`` consults: every
        fingerprint is the same as when it reads its inputs one by one.
        """
        groups = {tuple(check.modules) for check in checks} - self.group_sources.keys()
        if self.workers == 1 or sum(map(len, groups)) < PARALLEL_READ_MODULES:
            return
        ordered = sorted(groups, key=len, reverse=True)
        with ProcessPoolExecutor(max_workers=self.workers) as executor:
            inventories = executor.map(partial(_complete_inventory, self.root), ordered)
            complete = {
                group: sources
                for group, sources in zip(ordered, inventories, strict=True)
                if sources is not None
            }
            self.group_sources |= complete
            unread = sorted(set().union(*complete.values()) - self.digests.keys())
            digests = executor.map(_file_digest, unread, chunksize=64)
            self.digests |= zip(unread, digests, strict=True)
            if any(check.kind == "challenge" for check in checks):
                self._read_compiled(executor, complete)

    def _read_compiled(
        self, executor: ProcessPoolExecutor, groups: dict[tuple[str, ...], set[Path]]
    ) -> None:
        """Hash every compiled module that the challenge pairs can load."""
        modules = _challenge_compiled_modules(self.root, set().union(*groups.values()))
        unread = sorted(modules - self.compiled_digests.keys())
        digests = executor.map(
            partial(_compiled_digest, self.root), unread, chunksize=16
        )
        self.compiled_digests |= zip(unread, digests, strict=True)

    def _checker_digest(self, kind: str) -> str:
        if kind not in self.checker_digests:
            self.checker_digests[kind] = checker_digest(self.root, kind)
        return self.checker_digests[kind]

    def _covers(self, module: str) -> bool:
        """Whether this run validates the unit that owns the module."""
        return self.units is None or unit_name(module) in self.units

    def keep_unchecked(self, *, lint: bool) -> None:
        """Carry over the receipts that a lint or a quality run did not look at.

        Those are the other command's, and the ones of units outside ``units``.
        """
        self.used = {
            key: receipt
            for key, receipt in self.receipts.items()
            if key.startswith("lint:") is not lint
            or not self._covers(key.split(":")[1])
        } | self.used

    def check[T](
        self,
        kind: str,
        modules: list[str],
        validate: Callable[[], list[T]],
        metadata: Any = None,
    ) -> list[T]:
        """Run on a miss and retain only passes; failures never create receipts."""
        return self.check_all([Check(kind, modules, validate, metadata)], workers=1)[0]

    def check_all[T](
        self, checks: Sequence[Check[T]], *, workers: int | None = None
    ) -> list[list[T]]:
        """Run every missed check concurrently; return errors in check order.

        Fingerprints, hit/miss counts and receipts are computed and recorded on
        the calling thread, so worker threads only run the validators. Checks of
        units outside ``units`` are skipped: no errors, and no receipt.
        """
        keys: dict[int, str] = {}
        expected: dict[int, dict[str, Any]] = {}
        missed: list[int] = []
        self._read_inputs([check for check in checks if self._covers(check.modules[0])])
        for index, check in enumerate(checks):
            if not self._covers(check.modules[0]):
                continue
            digest = self.fingerprint(check.modules, check.metadata, kind=check.kind)
            keys[index] = f"{check.kind}:{check.modules[0]}"
            if check.kind == "challenge":
                keys[index] += f":{digest}"
            expected[index] = {
                "fingerprint": digest,
                "modules": check.modules,
                "passed": True,
                "checker": self._checker_digest(check.kind),
            }
            if not self.refresh and (
                self.receipts.get(keys[index]) == expected[index]
                or self.fallback_receipts.get(keys[index]) == expected[index]
            ):
                self.hits += 1
                LOGGER.info("%s: cache hit", keys[index])
            else:
                self.misses += 1
                missed.append(index)
        outcomes = run_ordered(
            [_timed(keys[index], checks[index].validate) for index in missed],
            self.workers if workers is None else workers,
        )
        results: list[list[T]] = [[] for _ in checks]
        for index, errors in zip(missed, outcomes, strict=True):
            results[index] = errors
        for index, key in keys.items():
            if not results[index]:
                self.used[key] = expected[index]
        return results

    def save(self) -> None:
        """Publish only receipts used in this run, pruning deleted/changed projects."""
        write_receipts(self.directory, self.used)
        LOGGER.info(
            "Validation: %d cached checks, %d fresh checks", self.hits, self.misses
        )


def _timed[T](key: str, validate: Callable[[], list[T]]) -> Callable[[], list[T]]:
    def run() -> list[T]:
        LOGGER.info("%s: validating", key)
        start = time.monotonic()
        errors = validate()
        LOGGER.info(
            "%s: %s in %.1fs",
            key,
            "failed" if errors else "passed",
            time.monotonic() - start,
        )
        return errors

    return run


def _lint_unit(root: Path, modules: list[str]) -> list[str]:
    """Lint one unit; output is buffered so concurrent units stay readable."""
    process = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/ci/lint-project.lean", *modules],
        cwd=root,
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if process.returncode == 0:
        LOGGER.info("lint:%s: %s", modules[0], process.stdout.strip())
        return []
    return [
        f"{modules[0]}: lint failed with exit code {process.returncode}\n"
        + process.stdout.rstrip()
    ]


def lint_pool(root: Path, cache: ValidationCache) -> list[str]:
    """Lint owned declarations once per unit, importing every owned module."""
    checks = [
        Check("lint", modules, lambda modules=modules: _lint_unit(root, modules))
        for modules in pool_units(root)
    ]
    results = cache.check_all(checks, workers=LINT_WORKERS)
    return [error for errors in results for error in errors]


def merge_receipts(directory: Path, fragments: list[Path]) -> int:
    """Add shards' pass receipts to the cache; return how many were added.

    Each fragment is a receipts file or a directory of downloaded ones.

    A receipt only counts where the assembling job computes the same
    fingerprint for the same modules, so merging cannot certify other inputs.
    """
    receipts = read_receipts(directory / "passes.json")
    added = 0
    files = [
        file
        for fragment in fragments
        for file in (
            sorted(fragment.rglob("passes.json")) if fragment.is_dir() else [fragment]
        )
    ]
    for fragment in files:
        for key, receipt in read_receipts(fragment).items():
            if isinstance(receipt, dict) and receipts.get(key) != receipt:
                receipts[key] = receipt
                added += 1
    write_receipts(directory, receipts)
    return added


def main() -> int:
    """Run a cached check, merge receipts, or print the checkers' digest."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("check", choices=("lint", "quality", "merge", "checkers"))
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--cache", type=Path, default=Path(".lake/validation-cache/v1"))
    parser.add_argument("--refresh", action="store_true")
    parser.add_argument(
        "--fallback-receipts",
        type=Path,
        help="Try the pre-recovery receipt candidates.",
    )
    parser.add_argument(
        "--units",
        nargs="+",
        help="Lint or audit only these projects; repository-wide checks still run.",
    )
    parser.add_argument("fragments", nargs="*", type=Path)
    arguments = parser.parse_args()
    logging.basicConfig(level=logging.INFO, format="validation: %(message)s")
    root = arguments.repo.resolve()
    if arguments.check == "checkers":
        print(checker_digest(root))
        return 0
    if arguments.check == "merge":
        added = merge_receipts(root / arguments.cache, arguments.fragments)
        LOGGER.info("Merged %d shard receipts", added)
        return 0
    cache = ValidationCache(
        root,
        root / arguments.cache,
        refresh=arguments.refresh,
        fallback=root / arguments.fallback_receipts
        if arguments.fallback_receipts
        else None,
        units=frozenset(arguments.units) if arguments.units else None,
    )
    if arguments.check == "lint":
        errors = lint_pool(root, cache)
    else:
        from lean_pool.quality import run_checks

        errors = run_checks(root, validation_cache=cache)
    cache.keep_unchecked(lint=arguments.check == "lint")
    for error in errors:
        print(error if isinstance(error, str) else error.format(root))
    if errors:
        return 1
    cache.save()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
