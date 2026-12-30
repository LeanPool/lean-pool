"""CLI entry point for the exposition site generator.

Run with ``uv run python -m lean_pool.exposition --dump <jsonl>
--repo-root <path> --out <dir> [--commit <sha>]`` from ``python/``.
"""

import logging
import sys
from pathlib import Path

import click

from lean_pool.exposition.generate import generate_site

try:
    import resource
except ImportError:  # Windows has no `resource`; the site is generated all the same.
    resource = None


def peak_memory_gibibytes() -> float | None:
    """Return the most memory that one process held, where the platform reports it.

    The projects are built in child processes. Linux counts kibibytes and macOS bytes.
    """
    if resource is None:
        return None
    peak = max(
        resource.getrusage(whose).ru_maxrss
        for whose in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN)
    )
    return peak / (1024**3 if sys.platform == "darwin" else 1024**2)


@click.command()
@click.option(
    "--dump",
    "dump_path",
    type=click.Path(exists=True, dir_okay=False, path_type=Path),
    required=True,
    help="Extractor JSONL dump (one JSON object per declaration).",
)
@click.option(
    "--repo-root",
    "repo_root",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    required=True,
    help="Repository root containing LeanPool/ sources and project cards.",
)
@click.option(
    "--out",
    "out_dir",
    type=click.Path(file_okay=False, path_type=Path),
    required=True,
    help="Output directory for the generated static site.",
)
@click.option(
    "--commit",
    default="main",
    show_default=True,
    help="Commit SHA recorded in index.json and used for GitHub link metadata.",
)
@click.option(
    "--commands",
    "commands_path",
    type=click.Path(exists=True, dir_okay=False, path_type=Path),
    default=None,
    help="Extractor per-module command tables (JSONL) for the minimal-file builder.",
)
def cli(
    dump_path: Path,
    repo_root: Path,
    out_dir: Path,
    commit: str,
    commands_path: Path | None,
) -> None:
    """Generate the static exposition site from an extractor dump."""
    logging.basicConfig(level=logging.INFO, format="%(levelname)s %(message)s")
    summary = generate_site(
        dump_path=dump_path,
        repo_root=repo_root,
        out_dir=out_dir,
        commit=commit,
        commands_path=commands_path,
    )
    click.echo(
        f"Wrote {summary.projects} projects ({summary.decls} declarations, "
        f"{summary.edges} edges) to {out_dir}"
    )
    # The generator holds the whole pool, and a runner that runs out of memory
    # dies without a message: the trend has to be readable before that.
    peak = peak_memory_gibibytes()
    if peak is not None:
        click.echo(f"Peak memory of the largest process: {peak:.1f} GiB")


if __name__ == "__main__":
    cli()
