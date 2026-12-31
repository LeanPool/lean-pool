"""Coverage for recording and merging stages of the public Lake cache."""

from __future__ import annotations

import json
import os
import runpy
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/ci/merge-lake-cache-stages.py"
MERGER = runpy.run_path(str(SCRIPT))
merge = MERGER["merge"]
record = MERGER["record"]
StageError = MERGER["StageError"]

VERSION = "2026-03-17"
PLUGIN = ("6643a66937649ec0", "07bad6ef4336d99f.so")


def write_plan(path: Path, stages: dict[str, list[str]]) -> Path:
    """Write a plan of named stages and their pool modules."""
    path.write_text(json.dumps(stages), encoding="utf-8")
    return path


def write_stage(
    stage: Path,
    rows: list[tuple[str, str]],
    modules: dict[str, str],
    version: str = VERSION,
) -> Path:
    """Write a stage and its module receipt."""
    stage.mkdir(parents=True)
    lines = [json.dumps(version)] + [json.dumps(list(row)) for row in rows]
    (stage / "outputs.jsonl").write_text("\n".join(lines) + "\n", encoding="utf-8")
    (stage / "modules.json").write_text(json.dumps(modules), encoding="utf-8")
    for _, artifact in rows:
        (stage / artifact).write_bytes(artifact.encode())
    return stage


def module(index: int) -> tuple[str, str]:
    """Return a distinct module mapping."""
    return (f"{index:016x}", f"{index + 0xA000:016x}.ltar")


def test_merges_shards_and_deduplicates_the_plugin(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Check the exact stage archives and copy each unique file once."""
    stages = tmp_path / "stages"
    first = write_stage(
        stages / "00",
        [module(1), module(2), PLUGIN],
        {"LeanPool.A": module(1)[0], "LeanPool.B": module(2)[0]},
    )
    second = write_stage(
        stages / "01", [module(3), PLUGIN], {"LeanPool.C": module(3)[0]}
    )
    output = tmp_path / "out"
    plan = write_plan(
        tmp_path / "plan.json",
        {"00": ["LeanPool.A", "LeanPool.B"], "01": ["LeanPool.C"]},
    )
    checked = {}

    def verify(sources: dict[str, Path], lean: str) -> None:
        checked.update(sources)

    monkeypatch.setitem(merge.__globals__, "verify_artifact_hashes", verify)
    assert merge(stages, output, plan) == 4
    assert checked == {
        PLUGIN[1]: first / PLUGIN[1],
        module(1)[1]: first / module(1)[1],
        module(2)[1]: first / module(2)[1],
        module(3)[1]: second / module(3)[1],
    }
    lines = (output / "outputs.jsonl").read_text(encoding="utf-8").splitlines()
    assert lines[0] == json.dumps(VERSION)
    assert lines[1] == '["0000000000000001","000000000000a001.ltar"]'
    assert len(lines) == 5
    assert {path.name for path in output.iterdir()} == {"outputs.jsonl", *checked}


@pytest.mark.parametrize("mismatch", ["mapping", "bytes"])
def test_rejects_disagreeing_shards(tmp_path: Path, mismatch: str) -> None:
    """Shards agree on common mappings and common files."""
    stages = tmp_path / "stages"
    plan = write_plan(
        tmp_path / "plan.json", {"00": ["LeanPool.A"], "01": ["LeanPool.B"]}
    )
    write_stage(stages / "00", [module(1), PLUGIN], {"LeanPool.A": module(1)[0]})
    second = write_stage(
        stages / "01",
        [
            module(2),
            PLUGIN if mismatch != "mapping" else (PLUGIN[0], "123456789abcdef0.so"),
        ],
        {"LeanPool.B": module(2)[0]},
    )
    if mismatch == "bytes":
        (second / PLUGIN[1]).write_bytes(b"other bytes")
    expected = {
        "mapping": "disagree on the outputs",
        "bytes": "different bytes",
    }
    with pytest.raises(StageError, match=expected[mismatch]):
        merge(stages, tmp_path / "out", plan)
    assert not (tmp_path / "out").exists()


@pytest.mark.parametrize("owner", ["00", "01"])
def test_the_planned_stage_decides_a_disputed_module(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    owner: str,
) -> None:
    """A copy compiled only as an import is dropped, whichever stage comes first."""
    importer = {"00": "01", "01": "00"}[owner]
    stages, output = tmp_path / "stages", tmp_path / "out"
    other_copy = (module(1)[0], "123456789abcdef0.ltar")
    write_stage(stages / owner, [module(1)], {"LeanPool.A": module(1)[0]})
    write_stage(
        stages / importer, [other_copy, module(2)], {"LeanPool.B": module(2)[0]}
    )
    plan = write_plan(
        tmp_path / "plan.json", {owner: ["LeanPool.A"], importer: ["LeanPool.B"]}
    )
    monkeypatch.setitem(
        merge.__globals__, "verify_artifact_hashes", lambda sources, lean: None
    )
    assert merge(stages, output, plan) == 2
    assert "::warning::1 modules" in capsys.readouterr().out
    rows = (output / "outputs.jsonl").read_text(encoding="utf-8").splitlines()[1:]
    assert [tuple(json.loads(row)) for row in rows] == [module(1), module(2)]
    assert {path.name for path in output.iterdir()} == {
        "outputs.jsonl",
        module(1)[1],
        module(2)[1],
    }


def test_rejects_an_unrecognized_lake_format(tmp_path: Path) -> None:
    """An unsupported format fails even when all stages agree on it."""
    stages = tmp_path / "stages"
    write_stage(
        stages / "00", [module(1)], {"LeanPool.A": module(1)[0]}, version="2099-01-01"
    )
    plan = write_plan(tmp_path / "plan.json", {"00": ["LeanPool.A"]})
    with pytest.raises(StageError, match="unsupported Lake map format"):
        merge(stages, tmp_path / "out", plan)
    assert not (tmp_path / "out").exists()


@pytest.mark.parametrize(
    ("expected", "message"),
    [
        ({"00": ["LeanPool.A"], "01": ["LeanPool.B"]}, r"missing stages \['01'\]"),
        ({"01": ["LeanPool.A"]}, r"unexpected stages \['00'\]"),
        ({"00": ["LeanPool.NotA"]}, "missing modules"),
    ],
)
def test_requires_exact_stage_and_module_names(
    tmp_path: Path, expected: dict[str, list[str]], message: str
) -> None:
    """Reject unexpected or missing stages and misplaced module receipts."""
    stages = tmp_path / "stages"
    write_stage(stages / "00", [module(1)], {"LeanPool.A": module(1)[0]})
    plan = write_plan(tmp_path / "plan.json", expected)
    with pytest.raises(StageError, match=message):
        merge(stages, tmp_path / "out", plan)


@pytest.mark.parametrize("input_hash", ["0000000000000009", PLUGIN[0]])
def test_rejects_missing_module_archive_even_when_count_passes(
    tmp_path: Path, input_hash: str
) -> None:
    """An unrelated .ltar cannot replace the missing archive in the count."""
    stages = tmp_path / "stages"
    write_stage(
        stages / "00",
        [module(1), module(2), PLUGIN],
        {"LeanPool.A": module(1)[0], "LeanPool.B": input_hash},
    )
    plan = write_plan(tmp_path / "plan.json", {"00": ["LeanPool.A", "LeanPool.B"]})
    with pytest.raises(StageError, match="no staged archive for LeanPool.B"):
        merge(stages, tmp_path / "out", plan)


def test_rejects_reused_module_input_hash(tmp_path: Path) -> None:
    """A shard cannot satisfy two modules using one module's input hash."""
    stages = tmp_path / "stages"
    write_stage(
        stages / "00",
        [module(1), module(2)],
        {"LeanPool.A": module(1)[0], "LeanPool.B": module(1)[0]},
    )
    plan = write_plan(tmp_path / "plan.json", {"00": ["LeanPool.A", "LeanPool.B"]})
    with pytest.raises(StageError, match="reuses a module input hash"):
        merge(stages, tmp_path / "out", plan)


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
    """Each map row names a hash and a flat hash-named artifact file."""
    stages = tmp_path / "stages"
    stage = stages / "00"
    stage.mkdir(parents=True)
    lines = [json.dumps(VERSION), json.dumps(list(row))]
    (stage / "outputs.jsonl").write_text("\n".join(lines) + "\n", encoding="utf-8")
    plan = write_plan(tmp_path / "plan.json", {"00": ["LeanPool.A"]})
    with pytest.raises(StageError, match="unexpected row"):
        merge(stages, tmp_path / "out", plan)


@pytest.mark.parametrize("invalid", ["extra", "missing", "symlink"])
def test_rejects_extra_missing_and_linked_files(tmp_path: Path, invalid: str) -> None:
    """Require exactly the receipts and regular artifact files in each stage."""
    stages = tmp_path / "stages"
    stage = write_stage(stages / "00", [module(1)], {"LeanPool.A": module(1)[0]})
    artifact = stage / module(1)[1]
    if invalid == "extra":
        (stage / "extra.txt").write_text("extra\n", encoding="utf-8")
    else:
        artifact.unlink()
        if invalid == "symlink":
            artifact.symlink_to(stage / "outputs.jsonl")
    expected = {
        "extra": r"unexpected artifacts \['extra.txt'\]",
        "missing": r"missing artifacts \['000000000000a001.ltar'\]",
        "symlink": "not a regular file",
    }
    plan = write_plan(tmp_path / "plan.json", {"00": ["LeanPool.A"]})
    with pytest.raises(StageError, match=expected[invalid]):
        merge(stages, tmp_path / "out", plan)


@pytest.mark.parametrize("valid", [True, False])
def test_records_module_input_hashes_from_lake_traces(
    tmp_path: Path, valid: bool
) -> None:
    """Read Lake's depHash from the path for each named module."""
    stage = write_stage(tmp_path / "stage", [module(1), module(2)], {})
    traces = tmp_path / "traces"
    (traces / "LeanPool").mkdir(parents=True)
    (traces / "LeanPool/A.trace").write_text(
        json.dumps({"depHash": module(1)[0] if valid else module(3)[0]}),
        encoding="utf-8",
    )
    if valid:
        record(stage, traces, ["LeanPool.A"])
        assert json.loads((stage / "modules.json").read_text(encoding="utf-8")) == {
            "LeanPool.A": module(1)[0]
        }
    else:
        with pytest.raises(StageError, match="no staged archive for LeanPool.A"):
            record(stage, traces, ["LeanPool.A"])


def test_pinned_lake_stage_verifies_and_detects_corruption(tmp_path: Path) -> None:
    """Build and stage real artifacts, then reject a corrupt archive's bytes."""
    pin = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    tools = (
        elan_home / "toolchains" / pin.replace("/", "--").replace(":", "---") / "bin"
    )
    lake = tools / "lake"
    if not lake.is_file():
        if os.environ.get("LEAN_POOL_REQUIRE_TEST_TOOLCHAIN") == "1":
            pytest.fail("required pinned Lean toolchain unavailable")
        pytest.skip("pinned Lean toolchain unavailable")

    (tmp_path / "lakefile.toml").write_text(
        'name = "cache_fixture"\nenableArtifactCache = true\n\n'
        '[[lean_lib]]\nname = "LeanPool"\nglobs = ["LeanPool.**"]\n',
        encoding="utf-8",
    )
    (tmp_path / "LeanPool").mkdir()
    (tmp_path / "LeanPool/A.lean").write_text(
        "def alpha : Nat := 1\n", encoding="utf-8"
    )
    stages = tmp_path / "stages"
    stage = stages / "00"
    env = {**os.environ, "LAKE_CACHE_DIR": str(tmp_path / "cache")}
    commands = [
        [str(lake), "build", "LeanPool.A", "-o", "outputs.jsonl"],
        [str(lake), "cache", "stage", "outputs.jsonl", str(stage)],
        [
            sys.executable,
            str(SCRIPT),
            "record",
            str(stage),
            "--trace-root",
            ".lake/build/lib/lean",
            "LeanPool.A",
        ],
    ]
    for command in commands:
        result = subprocess.run(
            command, cwd=tmp_path, env=env, capture_output=True, text=True, check=False
        )
        assert result.returncode == 0, result.stdout + result.stderr
    plan = write_plan(tmp_path / "plan.json", {"00": ["LeanPool.A"]})
    assert merge(stages, tmp_path / "out", plan, str(tools / "lean")) == 1

    [archive] = stage.glob("*.ltar")
    archive.write_bytes(archive.read_bytes() + b"corrupt")
    with pytest.raises(StageError, match="Lake hash mismatch"):
        merge(stages, tmp_path / "corrupt", plan, str(tools / "lean"))
    assert not (tmp_path / "corrupt").exists()
