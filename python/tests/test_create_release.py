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


def _run(
    tmp_path: Path,
    toolchain: str,
    releases: str,
    *,
    drafts: str = "",
    tags: str = "",
    list_status: int = 0,
    tags_status: int = 0,
) -> tuple[int, str]:
    """Run the release step with a fake ``gh`` and return its status and create call.

    The fake lists ``drafts`` too unless the step asks for them to be left out,
    as the real listing does for a token that may write.
    """
    (tmp_path / "lean-toolchain").write_text(toolchain + "\n")
    (tmp_path / "releases").write_text(releases)
    (tmp_path / "drafts").write_text(drafts)
    (tmp_path / "tags").write_text(tags)
    binaries = tmp_path / "bin"
    binaries.mkdir()
    fake = binaries / "gh"
    fake.write_text(
        "#!/bin/sh\n"
        'case "$1 $2" in\n'
        '  "release list")\n'
        '    case " $* " in *" --exclude-drafts "*) ;; *) cat drafts ;; esac\n'
        '    cat releases; exit "$LIST_STATUS" ;;\n'
        '  "api --paginate")\n'
        '    case "$3" in\n'
        "      repos/LeanPool/lean-pool/git/matching-refs/tags/*) ;;\n"
        "      *) exit 2 ;;\n"
        "    esac\n"
        '    cat tags; exit "$TAGS_STATUS" ;;\n'
        "esac\n"
        'echo "$@" > created\n'
    )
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
            "TAGS_STATUS": str(tags_status),
        },
        check=False,
    )
    created = tmp_path / "created"
    return result.returncode, created.read_text() if created.exists() else ""


def test_release_has_no_path_filter() -> None:
    """A path filter sees only 3,000 files, so a large bump would skip its release."""
    assert _workflow()[True]["push"] == {"branches": ["main"]}


def test_missing_release_targets_the_pushed_commit(tmp_path: Path) -> None:
    """An rc release with the same prefix does not count as the final one."""
    status, created = _run(
        tmp_path, "leanprover/lean4:v4.36.0", "v4.36.0-rc2\nv4.35.0\n"
    )
    assert status == 0
    assert created.startswith("release create v4.36.0 --target abc123 ")


@pytest.mark.parametrize(
    ("toolchain", "releases"),
    [
        ("leanprover/lean4:v4.36.0", "v4.36.0\nv4.35.0\n"),
        ("leanprover/lean4:nightly-2026-11-30", "v4.35.0\n"),
    ],
)
def test_nothing_to_release(tmp_path: Path, toolchain: str, releases: str) -> None:
    """Existing releases and toolchains that are not releases are left alone."""
    assert _run(tmp_path, toolchain, releases) == (0, "")


def test_failed_lookup_creates_nothing(tmp_path: Path) -> None:
    """A failed request must not look like a missing release."""
    status, created = _run(tmp_path, "leanprover/lean4:v4.36.0", "", list_status=1)
    assert status != 0
    assert created == ""


def test_a_draft_is_not_a_release(tmp_path: Path) -> None:
    """A draft has no tag yet, so the version is still unpublished."""
    status, created = _run(
        tmp_path, "leanprover/lean4:v4.36.0", "v4.35.0\n", drafts="v4.36.0\n"
    )
    assert status == 0
    assert created.startswith("release create v4.36.0 --target abc123 ")


def test_an_existing_tag_without_a_release_stops(tmp_path: Path) -> None:
    """GitHub would publish the commit that tag names, not the pushed one."""
    status, created = _run(
        tmp_path,
        "leanprover/lean4:v4.36.0",
        "v4.35.0\n",
        tags="refs/tags/v4.36.0\nrefs/tags/v4.36.0-rc2\n",
    )
    assert status != 0
    assert created == ""


def test_a_tag_with_the_same_prefix_does_not_stop_the_release(tmp_path: Path) -> None:
    """The tag lookup matches by prefix: the final version also finds its rc tags."""
    status, created = _run(
        tmp_path,
        "leanprover/lean4:v4.36.0",
        "v4.36.0-rc2\n",
        tags="refs/tags/v4.36.0-rc2\n",
    )
    assert status == 0
    assert created.startswith("release create v4.36.0 --target abc123 ")


def test_failed_tag_lookup_creates_nothing(tmp_path: Path) -> None:
    """A failed request must not look like a missing tag."""
    status, created = _run(
        tmp_path, "leanprover/lean4:v4.36.0", "v4.35.0\n", tags_status=1
    )
    assert status != 0
    assert created == ""
