"""Check that every new Lean version gets exactly one release."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest
import yaml

WORKFLOW = Path(__file__).resolve().parents[2] / ".github/workflows/create-release.yml"


def _workflow() -> dict:
    """Load the workflow; YAML reads its ``on`` key as ``True``."""
    return yaml.safe_load(WORKFLOW.read_text())


FAKE_GH = """#!/bin/sh
# Stands in for gh: answers from files and records every request that writes.
case "$1 $2" in
  "release list")
    # The real listing includes drafts for a token that may write.
    case " $* " in *" --exclude-drafts "*) ;; *) cat drafts ;; esac
    cat releases
    exit "$LIST_STATUS" ;;
  "release create")
    echo "$@" >> calls ;;
  "api --silent")
    # Creating a ref fails when the ref exists.
    if [ -s tag ] || [ "$CREATE_STATUS" != 0 ]; then exit 1; fi
    echo "$@" >> calls ;;
  "api repos/LeanPool/lean-pool/git/ref/tags/"*)
    if [ ! -s tag ]; then exit 1; fi
    cat tag ;;
  *)
    echo "unexpected gh call: $*" >&2
    exit 2 ;;
esac
"""
CREATE_TAG = (
    "api --silent --method POST repos/LeanPool/lean-pool/git/refs "
    "-f ref=refs/tags/v4.36.0 -f sha=abc123"
)
CREATE_RELEASE = "release create v4.36.0 --verify-tag "


def _run(
    tmp_path: Path,
    toolchain: str,
    releases: str,
    *,
    drafts: str = "",
    tag: str = "",
    list_status: int = 0,
    create_status: int = 0,
) -> tuple[int, list[str]]:
    """Run the release step with a fake ``gh``.

    Args:
        tmp_path: Directory the step runs in.
        toolchain: Content of ``lean-toolchain``.
        releases: Published release tags, one per line.
        drafts: Draft release tags, one per line.
        tag: Commit that the version's tag names, or empty when there is no tag.
        list_status: Exit status of the release listing.
        create_status: Exit status of creating a tag that does not exist.

    Returns:
        The step's exit status and the requests that wrote, in order.
    """
    (tmp_path / "lean-toolchain").write_text(toolchain + "\n")
    (tmp_path / "releases").write_text(releases)
    (tmp_path / "drafts").write_text(drafts)
    (tmp_path / "tag").write_text(tag)
    binaries = tmp_path / "bin"
    binaries.mkdir()
    fake = binaries / "gh"
    fake.write_text(FAKE_GH)
    fake.chmod(0o755)
    script = _workflow()["jobs"]["release"]["steps"][-1]["run"]
    result = subprocess.run(
        ["bash", "-c", script],
        cwd=tmp_path,
        env=os.environ
        | {
            "PATH": f"{binaries}:{os.environ['PATH']}",
            "GITHUB_SHA": "abc123",
            "GH_REPO": "LeanPool/lean-pool",
            "LIST_STATUS": str(list_status),
            "CREATE_STATUS": str(create_status),
        },
        check=False,
    )
    calls = tmp_path / "calls"
    return result.returncode, calls.read_text().splitlines() if calls.exists() else []


def _released(calls: list[str]) -> bool:
    """Report whether the calls are the tag at the pushed commit, then its release."""
    return (
        len(calls) == 2
        and calls[0] == CREATE_TAG
        and calls[1].startswith(CREATE_RELEASE)
    )


def test_release_has_no_path_filter() -> None:
    """A path filter sees only 3,000 files, so a large bump would skip its release."""
    assert _workflow()[True]["push"] == {"branches": ["main"]}


def test_missing_release_tags_the_pushed_commit_first(tmp_path: Path) -> None:
    """An rc release with the same prefix does not count as the final one."""
    status, calls = _run(tmp_path, "leanprover/lean4:v4.36.0", "v4.36.0-rc2\nv4.35.0\n")
    assert status == 0
    assert _released(calls)


@pytest.mark.parametrize(
    ("toolchain", "releases"),
    [
        ("leanprover/lean4:v4.36.0", "v4.36.0\nv4.35.0\n"),
        ("leanprover/lean4:nightly-2026-11-30", "v4.35.0\n"),
    ],
)
def test_nothing_to_release(tmp_path: Path, toolchain: str, releases: str) -> None:
    """Existing releases and toolchains that are not releases are left alone."""
    assert _run(tmp_path, toolchain, releases) == (0, [])


def test_failed_lookup_creates_nothing(tmp_path: Path) -> None:
    """A failed request must not look like a missing release."""
    status, calls = _run(tmp_path, "leanprover/lean4:v4.36.0", "", list_status=1)
    assert status != 0
    assert calls == []


def test_a_draft_is_not_a_release(tmp_path: Path) -> None:
    """A draft has no tag yet, so the version is still unpublished."""
    status, calls = _run(
        tmp_path, "leanprover/lean4:v4.36.0", "v4.35.0\n", drafts="v4.36.0\n"
    )
    assert status == 0
    assert _released(calls)


def test_a_tag_at_another_commit_stops_the_release(tmp_path: Path) -> None:
    """GitHub would publish the commit that tag names, not the pushed one."""
    status, calls = _run(
        tmp_path, "leanprover/lean4:v4.36.0", "v4.35.0\n", tag="def456\n"
    )
    assert status != 0
    assert calls == []


def test_a_rerun_publishes_the_tag_it_created(tmp_path: Path) -> None:
    """A run whose release request failed left its tag at the pushed commit."""
    status, calls = _run(
        tmp_path, "leanprover/lean4:v4.36.0", "v4.35.0\n", tag="abc123\n"
    )
    assert status == 0
    assert len(calls) == 1
    assert calls[0].startswith(CREATE_RELEASE)


def test_a_tag_that_cannot_be_created_or_read_stops_the_release(tmp_path: Path) -> None:
    """Without a tag at a known commit there is nothing safe to publish."""
    status, calls = _run(
        tmp_path, "leanprover/lean4:v4.36.0", "v4.35.0\n", create_status=1
    )
    assert status != 0
    assert calls == []
