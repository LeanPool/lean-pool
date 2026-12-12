# lean-pool python tooling

Tools for building, validating, and documenting `lean-pool`.

The Reservoir discovery CLI writes its local cache and report to
`.candidate-discovery/`. Project proposals go in
[Candidate Projects (#1209)](https://github.com/LeanPool/lean-pool/issues/1209).

Managed with [uv](https://docs.astral.sh/uv/).

LLM pull request reviews run through a private Codex worker; the heading of each
review names its model.
See [review operations](review-operations.md) for contributor-facing behavior.

## Setup

```bash
cd python
uv sync
```

## Layout

- `lean_pool/` — package modules
- `tests/` — pytest tests
- `pyproject.toml` — dependencies, ruff and pytest config
- `.python-version` — Python version pin (read by `uv`)

## Common commands

```bash
uv run pytest       # run tests
uv run ruff check   # lint
uv run ruff format  # format
uv run python -m lean_pool.quality --repo ..  # repository quality gates
```
