"""Cache isolated, per-project Lean extraction and assemble deterministic JSONL.

Run after ``lake build LeanPool``, inside ``lake env``. Lake's setup files
provide the transitive import inventory; missing inventories conservatively
invalidate against the whole pool instead of risking stale dependency data.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import logging
import math
import os
import shutil
import subprocess
import tempfile
import time
from collections.abc import Callable, Iterable
from concurrent.futures import Future, ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass
from pathlib import Path

from lean_pool.exposition.source_text import SourceFile, module_skeleton
from lean_pool.indexes import discovers_modules, project_modules

LOGGER = logging.getLogger(__name__)
OUTPUTS = ("declarations.jsonl", "commands.jsonl")
GLOBAL_INPUTS = (
    "lean-toolchain",
    "lake-manifest.json",
    "scripts/exposition/Extract.lean",
    "scripts/exposition/extract-all.sh",
    "python/lean_pool/exposition/source_text.py",
)
# Lean writes the outputs, and this driver keeps them as they are. So an edit here
# need not repeat four hours of extraction: a fingerprint holds the digest of the
# version whose outputs are still current. After an edit that changes how Lean is
# called or what is kept of its output, put the new file's digest here.
DRIVER = "python/lean_pool/exposition/extract.py"
DRIVER_DIGEST = "bae6a07131cd81b48d33400c2ca19f80936d8d8ce67640f6a2e497d9ad9db339"

# Build options reach the extractor through all consumed module artifacts.
# Missing public artifacts conservatively retain the build configuration.
BUILD_CONFIGURATION = "lakefile.toml"
COMPILED = Path(".lake/build/lib/lean")


def file_digest(path: Path) -> str:
    """Hash a file without loading large extraction outputs into memory."""
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def projects(root: Path) -> list[str]:
    """Read the generated index, including module-system import modifiers."""
    if discovers_modules(root):
        names = sorted(project_modules(root))
        if any(not (root / f"LeanPool/{name}.lean").is_file() for name in names):
            raise ValueError("project is missing its entry module")
        return names
    source = SourceFile.from_text((root / "LeanPool.lean").read_text())
    names = sorted(
        {name.split(".")[1] for name in module_skeleton(source).local_imports}
    )
    if not names or any(
        not (root / f"LeanPool/{name}.lean").is_file() for name in names
    ):
        raise ValueError("LeanPool.lean must import existing project entry modules")
    return names


def project_sources(root: Path, project: str) -> set[Path]:
    """Include project sources and all local transitive imports recorded by Lake."""
    sources = {root / f"LeanPool/{project}.lean"}
    sources.update((root / "LeanPool" / project).rglob("*.lean"))
    setup = root / f".lake/build/ir/LeanPool/{project}.setup.json"
    try:
        inventory = json.loads(setup.read_text())
        if inventory["name"] != f"LeanPool.{project}":
            raise ValueError("wrong module in setup file")
        imports = inventory["importArts"]
        if not isinstance(imports, dict):
            raise ValueError("invalid import inventory")
        for module in imports:
            path = root / (module.replace(".", "/") + ".lean")
            if path.is_file():
                sources.add(path)
            elif module.startswith("LeanPool."):
                raise ValueError(f"missing imported source: {module}")
    except (OSError, ValueError, KeyError, TypeError):
        LOGGER.warning(
            "%s: no usable Lake import inventory; hashing the whole pool", project
        )
        sources.update((root / "LeanPool").rglob("*.lean"))
        sources.add(root / "LeanPool.lean")
    return sources


def compiled_hashes(
    root: Path, sources: set[Path], digests: dict[Path, str] | None = None
) -> dict[Path, str | None]:
    """Identify present artifacts and absent companions; stream uncached content."""
    if digests is None:
        digests = {}
    identities = {}
    for source in sorted(sources):
        for suffix in ("olean", "olean.server", "olean.private"):
            artifact = (
                root / COMPILED / source.relative_to(root).with_suffix(f".{suffix}")
            )
            if not artifact.is_file():
                identities[artifact] = None
                continue
            cached = Path(f"{artifact}.hash")
            identity = (
                cached if cached.is_file() and cached.stat().st_size else artifact
            )
            if identity not in digests:
                digests[identity] = file_digest(identity)
            kind = "cached" if identity == cached else "artifact"
            identities[artifact] = f"{kind}:{digests[identity]}"
    return identities


def fingerprint(root: Path, project: str, digests: dict[Path, str]) -> str:
    """Hash sources, compiled modules, dependency pins, and extractor code.

    Hashing public, server and private artifacts instead of the configuration
    preserves reuse only when every consumed compiled artifact stays identical.
    """
    sources = project_sources(root, project)
    paths = sources | {root / name for name in GLOBAL_INPUTS}
    compiled = compiled_hashes(root, sources, digests)
    if any(
        compiled[root / COMPILED / source.relative_to(root).with_suffix(".olean")]
        is None
        for source in sources
    ):
        paths.add(root / BUILD_CONFIGURATION)
    inputs = {DRIVER: DRIVER_DIGEST}
    for path in sorted(paths):
        if path not in digests:
            digests[path] = file_digest(path)
        inputs[path.relative_to(root).as_posix()] = digests[path]
    inputs.update(
        {path.relative_to(root).as_posix(): value for path, value in compiled.items()}
    )
    return hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()


def cache_valid(directory: Path, expected: str) -> bool:
    """Reject partial, corrupt, and incompatible cached output pairs."""
    try:
        manifest = json.loads((directory / "manifest.json").read_text())
        return manifest["fingerprint"] == expected and all(
            file_digest(directory / name) == manifest["outputs"][name]
            for name in OUTPUTS
        )
    except (OSError, ValueError, KeyError, TypeError):
        return False


def positions(value: object, count: int) -> bool:
    """Whether a value is ``count`` coordinates as Lean reports a position.

    Lines and columns alternate; lines start at one and columns at zero.
    """
    return (
        isinstance(value, list)
        and len(value) == count
        and all(type(item) is int for item in value)
        and all(line >= 1 for line in value[0::2])
        and all(column >= 0 for column in value[1::2])
    )


def names(value: object) -> bool:
    """Whether a value is a list of declaration names."""
    return isinstance(value, list) and all(isinstance(item, str) for item in value)


def usable_declaration(record: dict) -> bool:
    """Whether the site generator can read a declaration.

    It subscripts the names, module, kind and both positions of every record,
    and looks up each name in the dependency lists a record carries.
    """
    return (
        all(isinstance(record.get(key), str) for key in ("id", "n", "m", "k"))
        and positions(record.get("r"), 4)
        and record["r"][:2] <= record["r"][2:]
        and positions(record.get("s"), 2)
        and all(names(record[key]) for key in ("deps", "tdeps") if key in record)
    )


def usable_commands(record: dict) -> bool:
    """Whether the site generator can read a module's command table.

    It looks up each name in the name lists an entry carries, and copies the
    entry's other fields to the site unread.
    """
    entries = record.get("c")
    return (
        isinstance(record.get("m"), str)
        and isinstance(entries, list)
        and all(
            isinstance(entry, dict)
            and all(names(entry[key]) for key in ("n", "sd", "nd") if key in entry)
            for entry in entries
        )
    )


class ProjectOutputError(ValueError):
    """Lean exited successfully but its output cannot be published."""


OMITTABLE_FAILURES = (subprocess.TimeoutExpired, ProjectOutputError)


def validate_output(path: Path, usable: Callable[[dict], bool]) -> None:
    """Require complete, nonempty, usable JSONL before caching an extraction."""
    records = 0
    try:
        with path.open(encoding="utf-8") as stream:
            for line in stream:
                record = json.loads(line)
                if not isinstance(record, dict) or not usable(record):
                    raise ProjectOutputError(f"Invalid extraction record in {path}")
                if not line.endswith("\n"):
                    raise ProjectOutputError(
                        f"Unterminated extraction record in {path}"
                    )
                records += 1
    except FileNotFoundError as error:
        raise ProjectOutputError(f"Missing extraction output {path.name}") from error
    except (json.JSONDecodeError, UnicodeDecodeError) as error:
        raise ProjectOutputError(f"Invalid extraction record in {path}") from error
    if records == 0:
        # Every project declares at least one result and one module, so an
        # empty file means the extractor silently produced nothing.
        raise ProjectOutputError(f"Empty extraction output in {path}")


@dataclass
class Extraction:
    """Result and timing of one isolated project extraction."""

    project: str
    directory: Path
    cached: bool
    seconds: float


@dataclass
class Failure:
    """One project whose extraction failed, and how long it ran."""

    project: str
    seconds: float
    reason: str


class ProjectError(Exception):
    """Carry a project's failed extraction to the loop that decides its effect."""

    def __init__(self, failure: Failure, error: Exception) -> None:
        """Keep the original error so that a failed run still raises it."""
        super().__init__(f"{failure.project}: {failure.reason}")
        self.failure = failure
        self.error = error


def describe(error: Exception) -> str:
    """Say in one line why a project's extraction failed."""
    if isinstance(error, subprocess.TimeoutExpired):
        return f"stopped at the time limit of {error.timeout:.0f} seconds"
    if isinstance(error, subprocess.CalledProcessError):
        return f"Lean exited with status {error.returncode}"
    return str(error)


def extract_project(
    root: Path,
    cache: Path,
    project: str,
    digest: str,
    lean: str,
    refresh: bool,
    seconds: float | None = None,
) -> Extraction:
    """Reuse a verified output pair or run Lean in this project's own environment.

    Lean is stopped after ``seconds``. The elan proxy replaces itself with the
    compiler, so stopping the child process stops the extraction.
    """
    started = time.monotonic()
    directory = cache / project / digest
    if not refresh and cache_valid(directory, digest):
        return Extraction(project, directory, True, time.monotonic() - started)
    directory.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(
        prefix="extract-", dir=directory.parent
    ) as temporary:
        staging = Path(temporary)
        command = [lean, "--run", "scripts/exposition/Extract.lean"]
        command += [str(staging / name) for name in OUTPUTS] + [f"LeanPool.{project}"]
        try:
            with (staging / "extract.log").open("w") as log:
                subprocess.run(
                    command,
                    cwd=root,
                    stdout=log,
                    stderr=log,
                    check=True,
                    timeout=seconds,
                )
            validate_output(staging / OUTPUTS[0], usable_declaration)
            validate_output(staging / OUTPUTS[1], usable_commands)
        except (*OMITTABLE_FAILURES, subprocess.CalledProcessError, OSError):
            shutil.copyfile(staging / "extract.log", directory.parent / "failed.log")
            LOGGER.exception(
                "%s failed; log: %s", project, directory.parent / "failed.log"
            )
            raise
        manifest = {"fingerprint": digest, "outputs": {}}
        manifest["outputs"] = {name: file_digest(staging / name) for name in OUTPUTS}
        (staging / "manifest.json").write_text(json.dumps(manifest) + "\n")
        if directory.exists():
            shutil.rmtree(directory)
        staging.replace(directory)
    elapsed = time.monotonic() - started
    LOGGER.info("%s: extracted in %.1fs", project, elapsed)
    return Extraction(project, directory, False, elapsed)


def combine(
    results: list[Extraction],
    destinations: tuple[Path, Path],
    omitted: Iterable[str] = (),
) -> None:
    """Concatenate in project order and exclude records owned by omitted projects."""
    omitted_modules = {f"LeanPool.{project}" for project in omitted}
    for name, destination in zip(OUTPUTS, destinations, strict=True):
        destination.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(
            dir=destination.parent, delete=False
        ) as output:
            temporary = Path(output.name)
            try:
                for result in results:
                    with (result.directory / name).open("rb") as source:
                        if omitted_modules:
                            for line in source:
                                module = json.loads(line)["m"]
                                owner = ".".join(module.split(".", 2)[:2])
                                if owner not in omitted_modules:
                                    output.write(line)
                        else:
                            shutil.copyfileobj(source, output)
                output.close()
                temporary.replace(destination)
            finally:
                temporary.unlink(missing_ok=True)


def prune_cache(
    cache: Path, results: list[Extraction], failed: list[Failure] | None = None
) -> None:
    """Save only current projects and their current generation in the CI cache.

    A project left out of this run keeps its directory, which holds the log of
    its failed extraction.
    """
    retained = {result.directory for result in results}
    current = {result.project for result in results}
    current.update(failure.project for failure in failed or [])
    for path in cache.iterdir():
        if path.is_dir():
            for generation in path.iterdir():
                if generation.is_dir() and generation not in retained:
                    shutil.rmtree(generation)
            if path.name not in current:
                shutil.rmtree(path)


def write_timings(
    destination: Path | None,
    started: float,
    results: list[Extraction],
    state: str,
    failed: list[Failure] | None = None,
) -> None:
    """Keep atomic progress diagnostics even if another project never finishes."""
    if destination is None:
        return
    destination.parent.mkdir(parents=True, exist_ok=True)
    report = {
        "seconds": time.monotonic() - started,
        "state": state,
        "projects": [asdict(item) for item in sorted(results, key=lambda x: x.project)],
        "failed": [
            asdict(item) for item in sorted(failed or [], key=lambda x: x.project)
        ],
    }
    with tempfile.NamedTemporaryFile(
        mode="w", dir=destination.parent, delete=False
    ) as output:
        temporary = Path(output.name)
        try:
            output.write(json.dumps(report, default=str, indent=2) + "\n")
            output.close()
            temporary.replace(destination)
        finally:
            temporary.unlink(missing_ok=True)


def attempt(
    root: Path,
    cache: Path,
    project: str,
    digest: str,
    lean: str,
    refresh: bool,
    seconds: float | None,
) -> Extraction:
    """Extract one project and time the failure of its own extraction."""
    started = time.monotonic()
    try:
        return extract_project(root, cache, project, digest, lean, refresh, seconds)
    except (*OMITTABLE_FAILURES, subprocess.CalledProcessError) as error:
        elapsed = time.monotonic() - started
        failure = Failure(project, elapsed, describe(error))
        raise ProjectError(failure, error) from error


def gather(
    futures: list[Future[Extraction]],
    results: list[Extraction],
    failed: list[Failure],
    max_omitted: int,
    report: Callable[[str], None],
) -> None:
    """Wait for every extraction, then raise the failure that stops the run.

    Completed siblings of a failed project stay cached for the next run, so
    nothing is cancelled.
    """
    failure: Exception | None = None
    for future in as_completed(futures):
        try:
            results.append(future.result())
        except ProjectError as error:
            failed.append(error.failure)
            # A nonzero status cannot distinguish a project error from an
            # extractor I/O failure. Only known project failures may be omitted.
            if (
                not isinstance(error.error, OMITTABLE_FAILURES)
                or len(failed) > max_omitted
            ):
                failure = failure or error.error
        except Exception as error:
            failure = failure or error
        report("failed" if failure else "in_progress")
    if failure is not None:
        raise failure


def positive_seconds(value: str | float) -> float:
    """Parse a positive, finite time limit in seconds."""
    seconds = float(value)
    if not math.isfinite(seconds) or seconds <= 0:
        raise ValueError("the project time limit must be positive and finite")
    return seconds


def run_extraction(
    root: Path,
    cache: Path,
    destinations: tuple[Path, Path],
    jobs: int = 2,
    lean: str = "lean",
    refresh: bool = False,
    timings: Path | None = None,
    project_seconds: float | None = None,
    max_omitted: int = 0,
    failed: list[Failure] | None = None,
) -> list[Extraction]:
    """Extract every indexed project, reusing only matching content-addressed data.

    Each project's Lean process is stopped after ``project_seconds``. Up to
    ``max_omitted`` projects that timed out or exited successfully with unusable
    output can be left out. Nonzero Lean exits always fail the run. Detected
    project failures are appended to ``failed``. The defaults set no time limit
    and require every extraction to succeed.
    """
    if jobs < 1:
        raise ValueError("jobs must be positive")
    if max_omitted < 0:
        raise ValueError("max_omitted cannot be negative")
    if project_seconds is not None:
        project_seconds = positive_seconds(project_seconds)
    started = time.monotonic()
    results: list[Extraction] = []
    failed = [] if failed is None else failed

    def report(state: str) -> None:
        write_timings(timings, started, results, state, failed)

    try:
        report("in_progress")
        names = projects(root)
        digests: dict[Path, str] = {}
        fingerprints = {name: fingerprint(root, name, digests) for name in names}
        LOGGER.info("Extracting %d projects (%d at a time)", len(names), jobs)
        with ThreadPoolExecutor(max_workers=jobs) as executor:
            futures = [
                executor.submit(
                    attempt,
                    root,
                    cache,
                    name,
                    fingerprints[name],
                    lean,
                    refresh,
                    project_seconds,
                )
                for name in names
            ]
            gather(futures, results, failed, max_omitted, report)
        results.sort(key=lambda result: result.project)
        succeeded = {result.project for result in results}
        combine(results, destinations, set(names) - succeeded)
        prune_cache(cache, results, failed)
        report("complete")
        return results
    except BaseException:
        try:
            report("failed")
        except Exception:
            LOGGER.exception("Could not write failed extraction timings")
        raise


def main() -> None:
    """Run extraction from the repository root with Lean's environment available."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "declarations", nargs="?", type=Path, default=Path("exposition-dump.jsonl")
    )
    parser.add_argument(
        "commands", nargs="?", type=Path, default=Path("exposition-commands.jsonl")
    )
    parser.add_argument("--cache", type=Path, default=Path(".lake/exposition-cache/v1"))
    parser.add_argument(
        "--jobs", type=int, default=int(os.environ.get("EXTRACT_JOBS", "2"))
    )
    parser.add_argument("--lean", default=os.environ.get("LEAN_CMD", "lean"))
    parser.add_argument(
        "--refresh", action="store_true", help="Re-extract even valid cache hits"
    )
    parser.add_argument(
        "--project-seconds",
        type=positive_seconds,
        default=os.environ.get("EXTRACT_PROJECT_SECONDS") or None,
        help="Stop one project's Lean process after this long (default: no limit)",
    )
    parser.add_argument(
        "--max-omitted",
        type=int,
        default=int(os.environ.get("EXTRACT_MAX_OMITTED", "0")),
        help="Omit at most this many projects with a timeout or unusable output",
    )
    arguments = parser.parse_args()
    logging.basicConfig(level=logging.INFO, format="exposition: %(message)s")
    started = time.monotonic()
    failed: list[Failure] = []
    try:
        results = run_extraction(
            Path.cwd(),
            arguments.cache.resolve(),
            (arguments.declarations, arguments.commands),
            arguments.jobs,
            arguments.lean,
            arguments.refresh,
            Path(".lake/exposition-timings.json"),
            arguments.project_seconds,
            arguments.max_omitted,
            failed,
        )
    finally:
        for failure in sorted(failed, key=lambda item: item.project):
            print(
                "::warning title=Exposition extraction failed::"
                f"{failure.project}: {failure.reason} "
                f"(ran {failure.seconds:.0f} seconds)",
                flush=True,
            )
    LOGGER.info(
        "Finished in %.1fs; %d/%d cache hits; %d left out",
        time.monotonic() - started,
        sum(item.cached for item in results),
        len(results),
        len(failed),
    )


if __name__ == "__main__":
    main()
