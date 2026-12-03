"""Merge the build shards' Lake staging directories into one publication.

Used by the `Lake cache` workflow before the upload key is in reach. Each
shard ran `lake cache stage`, which writes `outputs.jsonl` (a format-version
line, then one `[input hash, artifact file]` row per build output) next to
the artifact files it names. This script accepts only that shape, so the
upload step receives plain data whatever the shards' build did:

* every row maps a 16-hex-digit input hash to a `<16 hex digits>.<ext>` file;
* each shard directory holds exactly the files its rows name, as regular
  files, besides `outputs.jsonl`;
* shards agree on the format version, on every input hash they share, and
  on the bytes of every artifact they share;
* the publication has at least as many module archives as the pool has
  modules, so a shard that built nothing cannot shrink the published map.

Usage:
    merge-lake-cache-stages.py STAGES_DIR OUTPUT_DIR --expect-modules N
"""

import argparse
import hashlib
import json
import re
import shutil
import sys
from pathlib import Path

MAP_NAME = "outputs.jsonl"
INPUT_HASH = re.compile(r"[0-9a-f]{16}")
ARTIFACT_NAME = re.compile(r"[0-9a-f]{16}\.[a-z]{1,8}")


class StageError(Exception):
    """A staging directory does not have the shape `lake cache stage` writes."""


def read_stage(stage: Path) -> tuple[str, dict[str, str]]:
    """Read one staging directory's format version and mappings.

    Args:
        stage: A directory written by `lake cache stage`.

    Returns:
        The format-version line and a map from input hash to artifact file.

    Raises:
        StageError: If the directory's map or files are not as expected.
    """
    map_path = stage / MAP_NAME
    if map_path.is_symlink() or not map_path.is_file():
        raise StageError(f"{stage}: no regular {MAP_NAME}")
    lines = map_path.read_text().splitlines()
    if not lines:
        raise StageError(f"{map_path}: empty")
    version = json.loads(lines[0])
    if not isinstance(version, str):
        raise StageError(f"{map_path}: first line is not a format version")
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
    check_files(stage, set(rows.values()))
    return version, rows


def check_files(stage: Path, artifacts: set[str]) -> None:
    """Require the stage to hold exactly its map and named artifacts.

    Raises:
        StageError: If a file is missing, extra, or not a regular file.
    """
    present = {path.name for path in stage.iterdir()} - {MAP_NAME}
    if missing := sorted(artifacts - present):
        raise StageError(f"{stage}: missing artifacts {missing[:5]}")
    if extra := sorted(present - artifacts):
        raise StageError(f"{stage}: unexpected files {extra[:5]}")
    for name in artifacts:
        path = stage / name
        if path.is_symlink() or not path.is_file():
            raise StageError(f"{path}: not a regular file")


def digest(path: Path) -> str:
    """Return the SHA-256 of a file's contents."""
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def merge(stages: list[Path], output: Path, expect_modules: int) -> int:
    """Validate the stages and write their union to `output`.

    Returns:
        The number of mappings in the merged publication.

    Raises:
        StageError: If any stage is malformed or two stages disagree.
    """
    if not stages:
        raise StageError("no staging directories")
    versions: set[str] = set()
    rows: dict[str, str] = {}
    sources: dict[str, Path] = {}
    for stage in stages:
        version, stage_rows = read_stage(stage)
        versions.add(version)
        for input_hash, artifact in stage_rows.items():
            if rows.setdefault(input_hash, artifact) != artifact:
                raise StageError(f"shards disagree on the outputs of {input_hash}")
            source = sources.setdefault(artifact, stage / artifact)
            if source != stage / artifact and digest(source) != digest(
                stage / artifact
            ):
                raise StageError(f"shards hold different bytes for {artifact}")
    if len(versions) != 1:
        raise StageError(f"shards use different map formats: {sorted(versions)}")
    archives = sum(artifact.endswith(".ltar") for artifact in rows.values())
    if archives < expect_modules:
        raise StageError(f"{archives} module archives for {expect_modules} modules")
    output.mkdir(parents=True)
    for artifact, source in sources.items():
        shutil.copyfile(source, output / artifact)
    # Written as Lake writes it: compact rows after the format version.
    body = [json.dumps(versions.pop())]
    body += [
        json.dumps([key, rows[key]], separators=(",", ":")) for key in sorted(rows)
    ]
    (output / MAP_NAME).write_text("\n".join(body) + "\n")
    return len(rows)


def main() -> None:
    """Merge every staging directory under the given root."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("stages", type=Path, help="directory of shard stages")
    parser.add_argument("output", type=Path, help="new directory to write")
    parser.add_argument("--expect-modules", type=int, required=True)
    arguments = parser.parse_args()
    stages = sorted(path for path in arguments.stages.iterdir() if path.is_dir())
    try:
        count = merge(stages, arguments.output, arguments.expect_modules)
    except (StageError, ValueError) as error:
        print(f"::error::{error}", file=sys.stderr)
        sys.exit(1)
    print(f"Merged {len(stages)} shard stages: {count} mappings")


if __name__ == "__main__":
    main()
