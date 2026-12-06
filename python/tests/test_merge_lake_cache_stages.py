"""Merging shard stages for the Lake cache (`scripts/ci/merge-lake-cache-stages.py`)."""

from __future__ import annotations

import json
import runpy
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
MERGER = runpy.run_path(str(ROOT / "scripts/ci/merge-lake-cache-stages.py"))
merge = MERGER["merge"]
StageError = MERGER["StageError"]

VERSION = "2026-03-17"
PLUGIN = ("6643a66937649ec0", "07bad6ef4336d99f.so")


def write_stage(
    stage: Path,
    rows: list[tuple[str, str]],
    version: str = VERSION,
    contents: dict[str, bytes] | None = None,
) -> Path:
    """Write a staging directory the way `lake cache stage` does."""
    stage.mkdir(parents=True)
    lines = [json.dumps(version)] + [json.dumps(list(row)) for row in rows]
    (stage / "outputs.jsonl").write_text("\n".join(lines) + "\n")
    for _, artifact in rows:
        data = (contents or {}).get(artifact, artifact.encode())
        (stage / artifact).write_bytes(data)
    return stage


def module(index: int) -> tuple[str, str]:
    """Return a distinct module mapping."""
    return (f"{index:016x}", f"{index + 0xA000:016x}.ltar")


def test_merges_shards_and_deduplicates_the_plugin(tmp_path: Path) -> None:
    """Shared rows appear once; every artifact is copied; rows are compact."""
    first = write_stage(tmp_path / "s/00", [module(1), module(2), PLUGIN])
    second = write_stage(tmp_path / "s/01", [module(3), PLUGIN])
    output = tmp_path / "out"

    assert merge([first, second], output, expect_modules=3) == 4

    lines = (output / "outputs.jsonl").read_text().splitlines()
    assert lines[0] == json.dumps(VERSION)
    assert lines[1] == '["0000000000000001","000000000000a001.ltar"]'
    assert len(lines) == 5
    assert sorted(path.name for path in output.iterdir()) == sorted(
        ["outputs.jsonl", PLUGIN[1]] + [module(i)[1] for i in (1, 2, 3)]
    )


@pytest.mark.parametrize(
    ("second_rows", "contents", "message"),
    [
        ([(module(1)[0], module(9)[1])], None, "disagree on the outputs"),
        ([PLUGIN], {PLUGIN[1]: b"other bytes"}, "different bytes"),
    ],
)
def test_rejects_disagreeing_shards(
    tmp_path: Path,
    second_rows: list[tuple[str, str]],
    contents: dict[str, bytes] | None,
    message: str,
) -> None:
    """Two shards may not map one input differently or differ in an artifact."""
    first = write_stage(tmp_path / "s/00", [module(1), PLUGIN])
    second = write_stage(tmp_path / "s/01", second_rows, contents=contents)
    with pytest.raises(StageError, match=message):
        merge([first, second], tmp_path / "out", expect_modules=1)
    assert not (tmp_path / "out").exists()


def test_rejects_too_few_modules(tmp_path: Path) -> None:
    """A shard that built nothing cannot shrink the published map."""
    stage = write_stage(tmp_path / "s/00", [module(1), PLUGIN])
    with pytest.raises(StageError, match="1 module archives for 2 modules"):
        merge([stage], tmp_path / "out", expect_modules=2)


def test_rejects_mixed_formats(tmp_path: Path) -> None:
    """Every shard must use one map format version."""
    first = write_stage(tmp_path / "s/00", [module(1)])
    second = write_stage(tmp_path / "s/01", [module(2)], version="2099-01-01")
    with pytest.raises(StageError, match="different map formats"):
        merge([first, second], tmp_path / "out", expect_modules=2)


@pytest.mark.parametrize(
    "row",
    [
        ("0000000000000001", "../../etc/passwd"),
        ("0000000000000001", "0000000000000001.ltar/x"),
        ("not-a-hash", "000000000000a001.ltar"),
        ("0000000000000001", {"o": "000000000000a001.ltar"}),
    ],
)
def test_rejects_unexpected_rows(tmp_path: Path, row: tuple[str, object]) -> None:
    """Rows must name a hash and a flat, hash-named artifact file."""
    stage = tmp_path / "s/00"
    stage.mkdir(parents=True)
    lines = [json.dumps(VERSION), json.dumps(list(row))]
    (stage / "outputs.jsonl").write_text("\n".join(lines) + "\n")
    with pytest.raises(StageError, match="unexpected row"):
        merge([stage], tmp_path / "out", expect_modules=0)


def test_rejects_extra_missing_and_linked_files(tmp_path: Path) -> None:
    """A stage holds exactly its map and the regular files it names."""
    extra = write_stage(tmp_path / "extra", [module(1)])
    (extra / "run.sh").write_text("echo hi\n")
    with pytest.raises(StageError, match="unexpected files"):
        merge([extra], tmp_path / "out", expect_modules=1)

    missing = write_stage(tmp_path / "missing", [module(1)])
    (missing / module(1)[1]).unlink()
    with pytest.raises(StageError, match="missing artifacts"):
        merge([missing], tmp_path / "out", expect_modules=1)

    linked = write_stage(tmp_path / "linked", [module(1)])
    (linked / module(1)[1]).unlink()
    (linked / module(1)[1]).symlink_to(tmp_path / "missing/outputs.jsonl")
    with pytest.raises(StageError, match="not a regular file"):
        merge([linked], tmp_path / "out", expect_modules=1)
