"""Tell how main's own Lean CI runs ended.

Main's run builds and checks the whole pool. A merge-queue run that checks only the
affected projects relies on it for all others, and main itself has to pick up what
the queue has built since its last successful run.
"""

from __future__ import annotations

import argparse
import logging
import os
import subprocess
from urllib.parse import urlencode

from lean_pool.ci_artifacts import github_json
from lean_pool.ci_validation_artifacts import MAIN_EVENTS

LOGGER = logging.getLogger(__name__)
# A newer push replaces a waiting run, which then says nothing about main.
UNDECIDED = {"cancelled", "skipped"}


def finished_runs(repository: str) -> list[dict]:
    """Main's runs that came to a verdict, the newest first."""
    query = urlencode({"branch": "main", "status": "completed", "per_page": 50})
    runs = github_json(
        f"repos/{repository}/actions/workflows/lean_action_ci.yml/runs?{query}"
    )["workflow_runs"]
    decided = [
        run
        for run in runs
        if run["head_branch"] == "main"
        and run["event"] in MAIN_EVENTS
        and run["conclusion"] not in UNDECIDED
    ]
    return sorted(decided, key=lambda run: run["id"], reverse=True)


def passed(repository: str) -> bool:
    """Whether main's newest verdict is a success."""
    return [run["conclusion"] for run in finished_runs(repository)][:1] == ["success"]


def last_passed(repository: str) -> str | None:
    """The newest commit of main whose run succeeded, if a recent one did."""
    return next(
        (
            run["head_sha"]
            for run in finished_runs(repository)
            if run["conclusion"] == "success"
        ),
        None,
    )


def main() -> int:
    """Answer one question; without a usable answer from GitHub, report failure."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("question", choices=("passed", "last-passed"))
    parser.add_argument("--repository", default=os.environ.get("GITHUB_REPOSITORY", ""))
    arguments = parser.parse_args()
    logging.basicConfig(level=logging.INFO)
    try:
        if arguments.question == "passed":
            return 0 if passed(arguments.repository) else 1
        commit = last_passed(arguments.repository)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError):
        LOGGER.exception("Could not read main's runs")
        return 1
    if commit is None:
        return 1
    print(commit)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
