"""Reuse the results of minimal files that would compile exactly as before.

A result is a function of the file's text, the toolchain, the pinned
dependencies and how the file is compiled, so its key hashes those and nothing
else. A file that imports the pool's own code also depends on that code: it has
no key and is always compiled. A timeout and an error of the environment are
never saved (:class:`~lean_pool.exposition.minimal_compile.Compilation`).

Results travel two ways. A run on main or on a pull request saves them in the
Actions cache. A merge queue run cannot read a pull request's cache, so every
run also uploads them as an artifact, and the queue reads those of the pull
requests it merges.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import logging
import os
import re
import subprocess
import tempfile
import zipfile
from collections.abc import Iterable
from pathlib import Path
from urllib.parse import urlencode

from lean_pool.ci_artifacts import RECOVERY_ERRORS, github_json
from lean_pool.ci_cache import local_roots
from lean_pool.ci_validation_artifacts import MAXIMUM_BYTES, receipts
from lean_pool.exposition import minimal_compile
from lean_pool.exposition.minimal_files import imported_modules
from lean_pool.queue_build import candidate_runs

LOGGER = logging.getLogger(__name__)
ARTIFACT = "exposition-verify-receipts"
MEMBER = "passes.json"
WORKFLOW = "exposition-verify.yml"
# `lakefile.toml` orders the packages on the path that `lean` searches.
ENVIRONMENT_INPUTS = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
# The builder names the commit in the comment that opens each file. It differs
# between a pull request and the merge queue, and Lean does not read it.
COMMIT_LINE = re.compile(
    r"^(Extracted from the Lean Pool project `[^`\n]*` \(commit )[^)\n]*(\)\.)$",
    re.MULTILINE,
)


def environment_digest(root: Path) -> str:
    """Hash everything but a file's own text that decides how it compiles."""
    digest = hashlib.sha256()
    paths = [root / name for name in ENVIRONMENT_INPUTS]
    for path in [*paths, Path(minimal_compile.__file__)]:
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def result_key(text: str, environment: str, pool_roots: Iterable[str]) -> str:
    """Name the result of a file; empty if the pool's own code decides it too."""
    roots = {module.split(".")[0] for module in imported_modules(text)}
    if roots & set(pool_roots):
        return ""
    without_commit = COMMIT_LINE.sub(r"\1\2", text, count=1)
    return hashlib.sha256(f"{environment}\n{without_commit}".encode()).hexdigest()


def result_keys(root: Path, files: Iterable[Path]) -> dict[Path, str]:
    """Name the results of assembled files under the checkout's configuration."""
    environment = environment_digest(root)
    pool_roots = local_roots(root)
    return {
        path: result_key(path.read_text(encoding="utf-8"), environment, pool_roots)
        for path in files
    }


def load_results(path: Path) -> dict[str, dict]:
    """Read saved results; none is a normal start and only costs time."""
    try:
        return receipts(path.read_bytes())
    except (OSError, ValueError, AttributeError):
        LOGGER.info("No saved results in %s", path)
        return {}


def save_results(path: Path, results: dict[str, dict]) -> None:
    """Write results in the format of the repository's validation receipts."""
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps({"version": 1, "receipts": results}) + "\n")
    temporary.replace(path)


def verified_run(repository: str, head: str) -> int | None:
    """Find the pull request run that verified ``head``, unless a later one failed."""
    query = urlencode({"event": "pull_request", "head_sha": head, "per_page": 100})
    runs = github_json(f"repos/{repository}/actions/workflows/{WORKFLOW}/runs?{query}")
    latest = max(runs["workflow_runs"], key=lambda run: run["id"], default=None)
    return latest["id"] if latest and latest["conclusion"] == "success" else None


def download_results(repository: str, run: int) -> dict[str, dict]:
    """Read one bounded JSON member of a run's artifact without unpacking it."""
    listing = github_json(
        f"repos/{repository}/actions/runs/{run}/artifacts?per_page=100"
    )
    matches = [
        artifact["id"]
        for artifact in listing["artifacts"]
        if artifact["name"] == ARTIFACT and not artifact["expired"]
    ]
    if not matches:
        return {}
    endpoint = f"repos/{repository}/actions/artifacts/{max(matches)}/zip"
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["gh", "api", endpoint], stdout=archive, check=True, timeout=60)
        with zipfile.ZipFile(archive) as wrapper:
            if wrapper.getinfo(MEMBER).file_size > MAXIMUM_BYTES:
                raise ValueError("saved results are too large")
            return receipts(wrapper.read(MEMBER))


def restore_queued(
    root: Path, repository: str, base: str, head: str, destination: Path
) -> None:
    """Add what the merged pull requests' own runs found to the saved results."""
    results = load_results(destination)
    for candidate in candidate_runs(root, repository, base, head):
        try:
            run = verified_run(repository, candidate["head"])
            if run is None:
                continue
            recovered = download_results(repository, run)
            results |= recovered
            LOGGER.info("Read %d results of run %d", len(recovered), run)
        except RECOVERY_ERRORS:
            LOGGER.exception("No results for %s; compiling", candidate["head"])
    save_results(destination, results)


def main() -> None:
    """Collect the results that a merge queue run may reuse."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", default=os.environ.get("GITHUB_REPOSITORY", ""))
    parser.add_argument("--base", required=True)
    parser.add_argument("--head", required=True)
    parser.add_argument("--results", type=Path, required=True)
    arguments = parser.parse_args()
    logging.basicConfig(level=logging.INFO, format="minimal-results: %(message)s")
    try:
        restore_queued(
            Path.cwd(),
            arguments.repository,
            arguments.base,
            arguments.head,
            arguments.results,
        )
    except RECOVERY_ERRORS:
        LOGGER.exception("Queued results unavailable; every file is compiled")


if __name__ == "__main__":
    main()
