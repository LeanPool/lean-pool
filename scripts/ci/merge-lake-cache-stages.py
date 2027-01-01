"""Check the Lake cache stages and merge them into one publication.

The build job records the input hash from each planned module's Lake
trace. The publisher requires the expected stages and checks that each
expected module has an archive in its shard's map. It only accepts
regular files named by valid mappings, and each artifact must match its
Lake content hash. Files of one name must hold the same bytes in every stage.

A stage also maps what its projects import from another stage's projects. If
the two compiled such a module to different bytes, the stage that was planned
to build it decides. Modules compiled against the other copy are then not found
by a build; the next publication replaces them. Stages must agree on everything
that no stage was planned to build, such as the linter plugin.

Usage:
    merge-lake-cache-stages.py record STAGE --trace-root TRACE_ROOT MODULE ...
    merge-lake-cache-stages.py merge STAGES OUTPUT --plan PLAN
"""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

MAP_NAME = "outputs.jsonl"
# Lake.CacheMap.schemaVersion in the pinned toolchain.
MAP_SCHEMA_VERSION = "2026-03-17"
MODULES_NAME = "modules.json"
INPUT_HASH = re.compile(r"[0-9a-f]{16}")
ARTIFACT_NAME = re.compile(r"[0-9a-f]{16}\.[a-z]{1,8}")
STAGE_NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]*")

# Use the pinned toolchain's own implementation. This program imports
# only Lake and reads bytes without interpreting any staged output.
HASH_CHECKER = """
import Lake.Build.Trace

open Lean

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let request ← IO.ofExcept (Json.parse input)
  let checks ← IO.ofExcept (fromJson? (α := Array (String × String)) request)
  for (path, expected) in checks do
    let actual ← Lake.computeBinFileHash path
    unless actual.hex == expected do
      let message := s!"{path}: Lake hash mismatch"
      throw <| IO.userError s!"{message} (expected {expected}, got {actual.hex})"
"""


class StageError(Exception):
    """A Lake cache stage or its build plan failed publication validation."""


def unique_object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    """Reject duplicate keys in a JSON object."""
    result: dict[str, object] = {}
    for name, value in pairs:
        if name in result:
            raise StageError(f"duplicate JSON key {name!r}")
        result[name] = value
    return result


def regular_file(path: Path) -> None:
    """Require a plain file, without following symlinks."""
    if path.is_symlink() or not path.is_file():
        raise StageError(f"{path}: not a regular file")


def read_object(path: Path) -> dict[str, object]:
    """Read a JSON object from a regular file."""
    regular_file(path)
    content = json.loads(
        path.read_text(encoding="utf-8"), object_pairs_hook=unique_object
    )
    if not isinstance(content, dict):
        raise StageError(f"{path}: expected a JSON object")
    return content


def module_path(module: str) -> Path:
    """Convert a dotted pool module to a path relative to Lake's output root."""
    parts = module.split(".")
    if (
        len(parts) < 2
        or parts[0] != "LeanPool"
        or any(not part or any(ch in part for ch in "/\\\0") for part in parts)
    ):
        raise StageError(f"invalid pool module name: {module!r}")
    return Path(*parts)


def read_stage(stage: Path) -> dict[str, str]:
    """Read a stage's mappings in the pinned Lake format."""
    map_path = stage / MAP_NAME
    regular_file(map_path)
    lines = map_path.read_text(encoding="utf-8").splitlines()
    if not lines:
        raise StageError(f"{map_path}: empty")
    version = json.loads(lines[0])
    if version != MAP_SCHEMA_VERSION:
        raise StageError(f"{map_path}: unsupported Lake map format {version!r}")
    rows: dict[str, str] = {}
    for number, line in enumerate(lines[1:], start=2):
        row = json.loads(line)
        if (
            not isinstance(row, list)
            or len(row) != 2
            or not all(isinstance(value, str) for value in row)
            or not INPUT_HASH.fullmatch(row[0])
            or not ARTIFACT_NAME.fullmatch(row[1])
        ):
            raise StageError(f"{map_path}:{number}: unexpected row {line!r}")
        if rows.setdefault(row[0], row[1]) != row[1]:
            raise StageError(f"{map_path}:{number}: {row[0]} is mapped twice")
    return rows


def check_members(label: str, expected: set[str], present: set[str], kind: str) -> None:
    """Require an exact set of names and report examples of any difference."""
    missing = sorted(expected - present)
    extra = sorted(present - expected)
    if missing or extra:
        raise StageError(
            f"{label}: missing {kind} {missing[:5]}, unexpected {kind} {extra[:5]}"
        )


def check_files(stage: Path, artifacts: set[str]) -> None:
    """Require the stage to hold exactly its two manifests and named artifacts."""
    present = {path.name for path in stage.iterdir()} - {MAP_NAME, MODULES_NAME}
    check_members(str(stage), artifacts, present, "artifacts")
    for name in artifacts:
        regular_file(stage / name)


def check_module_rows(
    stage: Path,
    modules: dict[str, object],
    expected: set[str],
    rows: dict[str, str],
) -> set[str]:
    """Match each planned module's actual input hash to a staged archive."""
    check_members(str(stage), expected, set(modules), "modules")
    inputs: set[str] = set()
    for module, value in modules.items():
        if not isinstance(value, str) or not INPUT_HASH.fullmatch(value):
            raise StageError(f"{stage}: invalid input hash for {module}")
        if not rows.get(value, "").endswith(".ltar"):
            raise StageError(f"{stage}: no staged archive for {module} ({value})")
        if value in inputs:
            raise StageError(f"{stage}: {module} reuses a module input hash ({value})")
        inputs.add(value)
    return inputs


def record(stage: Path, trace_root: Path, modules: list[str]) -> None:
    """Record the input hashes from Lake traces for the requested build targets."""
    if not modules or len(set(modules)) != len(modules):
        raise StageError("a stage needs a nonempty list of distinct module names")
    rows = read_stage(stage)
    hashes = {}
    for module in modules:
        trace = trace_root / module_path(module).with_suffix(".trace")
        hashes[module] = read_object(trace).get("depHash")
    check_module_rows(stage, hashes, set(modules), rows)
    (stage / MODULES_NAME).write_text(
        json.dumps(hashes, sort_keys=True, separators=(",", ":")) + "\n",
        encoding="utf-8",
    )


def read_plan(path: Path) -> dict[str, set[str]]:
    """Require a plan with distinct, nonempty stages and module lists."""
    plan = {}
    seen: set[str] = set()
    for stage, modules in read_object(path).items():
        if (
            not STAGE_NAME.fullmatch(stage)
            or not isinstance(modules, list)
            or not modules
            or not all(isinstance(module, str) for module in modules)
        ):
            raise StageError(f"{path}: invalid plan for stage {stage!r}")
        names = set(modules)
        if len(names) != len(modules) or names & seen:
            raise StageError(f"{path}: duplicate planned module in stage {stage!r}")
        for module in names:
            module_path(module)
        seen.update(names)
        plan[stage] = names
    if not plan:
        raise StageError(f"{path}: no stages in plan")
    return plan


def digest(path: Path) -> str:
    """Return a SHA-256 digest for comparing shared artifacts."""
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def verify_artifact_hashes(sources: dict[str, Path], lean: str) -> None:
    """Verify every distinct staged artifact against the Lake hash in its name."""
    targets = [
        (str(path.resolve()), artifact.split(".", maxsplit=1)[0])
        for artifact, path in sources.items()
    ]
    with tempfile.TemporaryDirectory(prefix="lake-stage-hashes-") as temporary:
        checker = Path(temporary) / "CheckHashes.lean"
        checker.write_text(HASH_CHECKER, encoding="utf-8")
        result = subprocess.run(
            [lean, "--run", str(checker)],
            input=json.dumps(targets),
            capture_output=True,
            text=True,
            check=False,
        )
    if result.returncode:
        details = (result.stderr + result.stdout).strip()
        raise StageError(f"checking Lake content hashes failed: {details}")


def collect(
    stages: Path, plan: dict[str, set[str]]
) -> tuple[dict[str, str], dict[str, Path]]:
    """Validate every stage and collect its mappings and artifact sources."""
    check_members(
        str(stages), set(plan), {path.name for path in stages.iterdir()}, "stages"
    )
    rows: dict[str, str] = {}
    sources: dict[str, Path] = {}
    planned: dict[str, str] = {}
    disputed: set[str] = set()
    for shard, expected in sorted(plan.items()):
        stage = stages / shard
        if stage.is_symlink() or not stage.is_dir():
            raise StageError(f"{stage}: not a regular stage directory")
        stage_rows = read_stage(stage)
        recorded = read_object(stage / MODULES_NAME)
        inputs = check_module_rows(stage, recorded, expected, stage_rows)
        if inputs & planned.keys():
            raise StageError(f"{stage}: stages reuse a module input hash")
        planned |= {input_hash: stage_rows[input_hash] for input_hash in inputs}
        check_files(stage, set(stage_rows.values()))
        for input_hash, artifact in stage_rows.items():
            if rows.setdefault(input_hash, artifact) != artifact:
                disputed.add(input_hash)
            path = stage / artifact
            source = sources.setdefault(artifact, path)
            if source != path and digest(source) != digest(path):
                raise StageError(f"shards hold different bytes for {artifact}")
    if unplanned := sorted(disputed - planned.keys()):
        raise StageError(f"shards disagree on the outputs of {unplanned[:5]}")
    if disputed:
        print(
            f"::warning::{len(disputed)} modules were compiled to different bytes in "
            "two shards; the copies of the shards planned to build them are published."
        )
    rows |= planned
    published = set(rows.values())
    return rows, {name: path for name, path in sources.items() if name in published}


def merge(stages: Path, output: Path, plan_path: Path, lean: str = "lean") -> int:
    """Validate the planned stages and write their union to the output directory."""
    plan = read_plan(plan_path)
    rows, sources = collect(stages, plan)
    expected = sum(map(len, plan.values()))
    archives = sum(artifact.endswith(".ltar") for artifact in rows.values())
    if archives < expected:
        raise StageError(f"{archives} module archives for {expected} modules")
    verify_artifact_hashes(sources, lean)
    output.mkdir(parents=True)
    for artifact, source in sources.items():
        shutil.copyfile(source, output / artifact)
    # Written as Lake writes it: compact rows after the format version.
    body = [json.dumps(MAP_SCHEMA_VERSION)]
    body += [
        json.dumps([key, rows[key]], separators=(",", ":")) for key in sorted(rows)
    ]
    (output / MAP_NAME).write_text("\n".join(body) + "\n", encoding="utf-8")
    return len(rows)


def main() -> None:
    """Record one stage's modules or merge all planned stages."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    subcommands = parser.add_subparsers(dest="command", required=True)
    record_command = subcommands.add_parser("record", help="record module traces")
    record_command.add_argument("stage", type=Path)
    record_command.add_argument("--trace-root", type=Path, required=True)
    record_command.add_argument("modules", nargs="+")
    merge_command = subcommands.add_parser("merge", help="check and merge the stages")
    merge_command.add_argument("stages", type=Path, help="directory of shard stages")
    merge_command.add_argument("output", type=Path, help="new directory to write")
    merge_command.add_argument("--plan", type=Path, required=True)
    merge_command.add_argument("--lean", default="lean", help="pinned Lean executable")
    arguments = parser.parse_args()
    try:
        if arguments.command == "record":
            record(arguments.stage, arguments.trace_root, arguments.modules)
        else:
            count = merge(
                arguments.stages, arguments.output, arguments.plan, arguments.lean
            )
            print(f"Merged shard stages: {count} mappings")
    except (StageError, ValueError, OSError) as error:
        print(f"::error::{error}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
