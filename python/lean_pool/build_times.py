"""Keep the CI build time of every pool module, to plan parallel builds with.

`record` runs after each build. It reads Lake's log and leaves the time of every
module the job compiled beside that module's outputs. Whatever hands the outputs
on, from a shard to the job that assembles the pool or from a pull request to the
merge queue and to main, hands on the times too. `collect` runs on main, where the
outputs of the whole pool are, and gathers the times in one small file, which main
saves for `scripts/ci/plan-build-shards.py`.

The build-time gate keeps its own receipts in the same files. Those name the
outputs they were measured for. The ones written here name none, so the gate never
accepts them in place of its own.
"""

import argparse
import json
import logging
import math
import subprocess
import sys
from pathlib import Path

from lean_pool.build_time_limits import (
    RECEIPT_SUFFIX,
    RECEIPT_VERSION,
    module_of,
    module_times,
)

LOGGER = logging.getLogger(__name__)
TIMES_VERSION = 1


def _receipt_path(root: Path, module: str) -> Path:
    """Where a module's build time is kept, beside its compiled outputs."""
    outputs = root / ".lake/build/lib/lean" / Path(*module.split("."))
    return outputs.with_name(outputs.name + RECEIPT_SUFFIX)


def _seconds(value: object) -> float | None:
    """A usable build time, or None."""
    if isinstance(value, bool) or not isinstance(value, int | float):
        return None
    return float(value) if math.isfinite(value) and value >= 0 else None


def _recorded(path: Path) -> float | None:
    """The build time in a receipt; None when there is none that can be read."""
    try:
        return _seconds(json.loads(path.read_text())["seconds"])
    except (OSError, ValueError, KeyError, TypeError):
        return None


def record(root: Path, log: str) -> int:
    """Leave each compiled module's time beside its outputs; return how many.

    The gate has already recorded the changed modules, with more detail. A
    receipt that has the log's time is therefore left alone.
    """
    written = 0
    for module, seconds in module_times(log).items():
        path = _receipt_path(root, module)
        if not path.parent.is_dir() or _recorded(path) == seconds:
            continue
        temporary = path.with_name(path.name + ".tmp")
        receipt = {"version": RECEIPT_VERSION, "seconds": seconds, "outputs": None}
        temporary.write_text(json.dumps(receipt, sort_keys=True) + "\n")
        temporary.replace(path)
        written += 1
    return written


def pool_modules(root: Path) -> list[str]:
    """Every tracked module of the pool."""
    listed = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "LeanPool"], cwd=root, text=True
    )
    modules = (module_of(path) for path in listed.split("\0"))
    return [module for module in modules if module is not None]


def collect(root: Path, output: Path) -> tuple[int, int]:
    """Gather the recorded times; return how many modules have one, of how many."""
    modules = pool_modules(root)
    times = {
        module: round(seconds, 1)
        for module in modules
        if (seconds := _recorded(_receipt_path(root, module))) is not None
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(
        json.dumps({"version": TIMES_VERSION, "seconds": times}, separators=(",", ":"))
    )
    return len(times), len(modules)


def load(path: Path) -> dict[str, float]:
    """Read collected times. Without a usable file the plan does without them."""
    try:
        document = json.loads(path.read_text())
        if document["version"] != TIMES_VERSION:
            raise ValueError(f"unknown version {document['version']!r}")
        times = {name: _seconds(value) for name, value in document["seconds"].items()}
    except FileNotFoundError:
        return {}
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        LOGGER.warning("ignoring the build times in %s: %r", path, error)
        return {}
    return {name: seconds for name, seconds in times.items() if seconds is not None}


def main(arguments: list[str] | None = None) -> int:
    """Command-line entry point."""
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    record_parser = commands.add_parser("record", help="keep the times in a build log")
    record_parser.add_argument("--log", type=Path, required=True)
    collect_parser = commands.add_parser("collect", help="gather all recorded times")
    collect_parser.add_argument("--output", type=Path, required=True)
    options = parser.parse_args(arguments)
    if options.command == "record":
        written = record(Path.cwd(), options.log.read_text(errors="replace"))
        print(f"Recorded the build time of {written} modules.")
        return 0
    known, total = collect(Path.cwd(), options.output)
    print(f"Collected the build times of {known} of {total} modules.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
