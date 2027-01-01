This file is a concatenation of README.md and CONTRIBUTING.md.

<p align="center">
  <img src="https://raw.githubusercontent.com/Vilin97/lean-pool/5b71e4c7f9c135dfcb11f691e97e3a61cbca3dec/logo.png" alt="Lean Pool logo" width="240">
</p>

# lean-pool

[![Lean Action CI](https://github.com/LeanPool/lean-pool/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/LeanPool/lean-pool/actions/workflows/lean_action_ci.yml)
[![Documentation](https://img.shields.io/badge/docs-online-blue)](https://leanpool.github.io/lean-pool/)
[![Exposition](https://img.shields.io/badge/exposition-online-8a4fff)](https://leanpool.github.io/lean-pool/exposition/)
[![Source profile](https://img.shields.io/endpoint?url=https%3A%2F%2Fvilin97.github.io%2Flean-source-profiler%2Fpool%2Fbadge.json)](https://vilin97.github.io/lean-source-profiler/pool/)
[![Zulip](https://img.shields.io/badge/Zulip-Lean_Pool-6492FE?logo=zulip&logoColor=white)](https://leanprover.zulipchat.com/#narrow/channel/619231-Lean-Pool)
[![Semantic Search](https://img.shields.io/badge/semantic_search-Octo-2f80ed)](https://octo.axiomatic-ai.com/search?scopes=repo%3ALeanPool%2Flean-pool)
[![License](https://img.shields.io/github/license/LeanPool/lean-pool)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.20513444.svg)](https://doi.org/10.5281/zenodo.20513444)
[![arXiv](https://img.shields.io/badge/arXiv-2609.25199-b31b1b)](https://arxiv.org/abs/2609.25199)

Lean Pool sits between [`mathlib`](https://github.com/leanprover-community/mathlib4) and [`merely-true`](https://github.com/merely-true/merely-true), preserving Lean 4 formalizations that don't fit mathlib's scope. Instead of mathlib's high-bar human review, it relies on deterministic linters and LLM judgment, so it can grow faster while staying `sorry`-free and pinned to the latest Mathlib. The one place a `sorry` appears is each project's `Challenge.lean`, which restates the project's main theorems as exercises and stays outside the verified library that `LeanPool.<Project>.Imports` exposes. Tau Ceti is also a pinned Lake dependency; import its modules directly instead of vendoring projects already in Tau Ceti or Mathlib. See [`MOTIVATION.md`](MOTIVATION.md) for the why, browse the API docs at <https://leanpool.github.io/lean-pool/>, and explore each project's dependency graph and declarations in the [exposition site](https://leanpool.github.io/lean-pool/exposition/).

Semantic search is also available via the [API](https://search.octo.axiomatic-ai.com/api/search).

Explore compile costs in the [LeanPool source profile](https://vilin97.github.io/lean-source-profiler/pool/),
from projects and files down to declarations and source lines.

<!-- BEGIN STATS -->
**710** formalization projects · **56,397,324** lines of Lean
<!-- END STATS -->

<sub>(stats above are refreshed daily by the [Daily documentation workflow](.github/workflows/docs-publish.yml) — edit [`python/lean_pool/stats.py`](python/lean_pool/stats.py), not the numbers)</sub>

So far, projects have been added by hand: each is a suitable, permissively licensed (Apache-2.0 or MIT) Lean repository, bumped to the latest Lean and Mathlib, made to pass [CI](.github/workflows/lean_action_ci.yml) — it builds warning-free and clears Mathlib's linters, the style checker, and the repository quality gates (no `sorry`/`admit` in the verified library, no axioms beyond `Classical.choice`/`propext`/`Quot.sound`, no `unsafe`/`partial`, file headers, size limits) — and an [LLM review](.github/REVIEW_RULES.md) of fit and significance, then merged.

### Getting started

Requires Lean (via [`elan`](https://leanprover-community.github.io/install/), with the toolchain pinned in [`lean-toolchain`](lean-toolchain)) and Python 3.13+ with [`uv`](https://docs.astral.sh/uv/).

```bash
make setup    # pull Mathlib oleans, build the whole pool (~1.5h), install Python tooling
```

To work on a single project you don't need the whole pool built — see the
[fast per-project build](CONTRIBUTING.md#dev-setup) in `CONTRIBUTING.md`.

### Using a project in your own work

Add Lean Pool to your `lakefile.toml` at a fixed commit, and use that commit's [`lean-toolchain`](lean-toolchain):

```toml
[[require]]
name = "lean-pool"
git = "https://github.com/LeanPool/lean-pool"
rev = "<commit>"
```

Run `lake update`, then import the project you need, for example `import LeanPool.RowlandPrimes.Imports`. If a [release](https://github.com/LeanPool/lean-pool/releases) matches your Lean version, you can pin its tag instead of a commit.

- **Dependencies.** Lake takes Mathlib, Tau Ceti and their dependencies at the revisions in Lean Pool's manifest, the ones CI checked the pool against. `lake update` also downloads Mathlib's prebuilt cache.
- **Build.** Lake compiles only the pool modules you import, plus the pool's small linter plugin. On Linux x86_64 you can download them prebuilt instead: run `.lake/packages/lean-pool/scripts/lake-cache-get.sh YourTarget`, which fetches what `YourTarget` needs and builds it. The cache is published daily from `main`, and each publication is kept for 30 days, so it helps only while your pinned commit is recent.
- **Your own Mathlib pin.** If your project also requires Mathlib directly, Lake uses your revision for the whole workspace. Pool modules are then compiled against a Mathlib they were not checked with. They treat every warning as an error, so a newer Mathlib can break them.
- **Module system.** Pool files use Lean's module system. Lake prints a warning for an importing file that does not start with `module`.

### Contributing

See [`CONTRIBUTING.md`](CONTRIBUTING.md) for pull requests and project proposals.
To add a project, please open a pull request yourself. If you are unable to, propose it in
[Candidate Projects (#1209)](https://github.com/LeanPool/lean-pool/issues/1209), which also lists every proposed project and its status.

Every PR, including drafts, gets an advisory compile-cost comment, refreshed
after pushes. PRs without added or modified Lean files get a no-files report.
The PR author or a maintainer can also comment `/profile` to rerun it.
Failed or zero-phase timed runs show unavailable timing
and are excluded from totals; errors and any successfully measured heartbeat
counts remain visible.

Accepted PRs enter GitHub’s merge queue. CI checks the combined changes against
current main without repeatedly updating authors’ branches. Each project owns
its YAML card and public `Imports.lean`; there is no shared import list to edit.
Conflicts in the same proof files still require a manual repair.

### Credits

Created as part of the [UW Lean Hackathon](https://uw2026leanhackathon.github.io/) by [Vasily Ilin](https://github.com/Vilin97) and [Justin Asher](https://github.com/justincasher).

### Difference from similar projects

[Tau Ceti](https://github.com/TauCetiProject/TauCeti) is another approach to solve the same problem. The differences are:
- Lean Pool accepts human-written projects, not just AI projects.
- Lean Pool is not a unified library like mathlib. Most projects are independent of each other.
- Lean Pool only accepts completed formalization projects.

[Palomar Registry](https://palomar-registry.org/) is also similar to Lean Pool. The differences are:
- Lean Pool maintains accepted projects.
- Lean Pool provides tools like search and documentation.
- Palomar is a registry, not a unified repository.

Projects accepted to the Palomar Registry may be submitted to Lean Pool, and priority will be given to them.

### Citation

To cite Lean Pool, use the [paper](https://arxiv.org/abs/2609.25199):

```bibtex
@misc{ilin2026leanpool,
  title = {{Lean Pool}: An {AI}-Maintained Archive of Formalized Mathematics},
  author = {Vasily Ilin},
  year = {2026},
  eprint = {2609.25199},
  archivePrefix = {arXiv},
  primaryClass = {cs.AI},
  doi = {10.48550/arXiv.2609.25199},
  url = {https://arxiv.org/abs/2609.25199}
}
```

# Contributing to Lean Pool

Lean Pool welcomes completed, medium- to large-scale formalizations of mathematics and related disciplines (see [`MOTIVATION.md`](MOTIVATION.md)). Browse [`LeanPool/`](LeanPool/) for examples and [the candidate criteria](candidates/CRITERIA.txt) for what we include.

## Opt out

If you would like to withdraw your project from Lean Pool, open an issue.

## Submitting a project

Do not vendor projects that are already in TauCeti or Mathlib. Both are Lake
dependencies: reuse their modules directly, and submit independent formalizations
or substantive extensions instead. Novelty review compares against Mathlib, Tau
Ceti, and the pool.

New project imports with fewer than 1,000 lines of Lean are exceptional.
Most projects that small fall short of the significance bar. Include the line
count and explain why the completed result is unusually significant in the PR
description if you are proposing an exception.
Count each project's own imported `.lean` source with `wc -l`. Exclude vendored
dependencies, generated import indexes, challenge/submission scaffolding, and
unrelated examples or tests. Each project is assessed on its own.

Please open a PR yourself, whether you are a person or an AI agent. If you are unable to, propose the project instead:

- **Open a content PR.** Add your project under `LeanPool/<YourProject>/`, register it in [`LeanPool/projects/<slug>.yaml`](LeanPool/projects/) — the card must declare `provenance` (`human`, `AI`, or `mix`; see below) — and regenerate the indexes with `lake exe mk_all`. Commit `LeanPool/<YourProject>/Imports.lean`, which publicly imports the verified project modules. Lake discovers all pool modules automatically; keep `LeanPool.lean` unchanged. To use a project, import `LeanPool.<YourProject>.Imports`.
- **Propose a project.** If you are unable to open a PR, comment on [Candidate Projects (#1209)](https://github.com/LeanPool/lean-pool/issues/1209) with the GitHub URL and a brief description. Name the part you want imported if your proposal covers only part of the repository. Do not open a new issue for a proposal. The first message there lists every proposed project and its status.

Either way the result must pass CI (build, linters, and quality checks — see [Linting and testing](#linting-and-testing)) and an [LLM review](.github/REVIEW_RULES.md) of fit and significance. The verified library of each accepted project must be `sorry`-free, introduce no axioms beyond `Classical.choice`/`propext`/`Quot.sound`, and avoid `unsafe`/`partial`. Each project card must also declare its **provenance** — who wrote the Lean proofs — as `human` (written by people), `AI` (mostly produced by an AI system), or `mix` (both contributed substantially). (Every PR gets an automatic proof-profile comment, refreshed after pushes and available on demand via `/profile`. It is informational, not a gate: added files get an absolute profile, while modified files get a base→head compile-cost comparison — useful for checking that a refactor doesn't regress compile time.)

A `block` on significance in the configured review stops the merge. The merge queue retains the block across pushes and review edits. A later configured significance pass clears it when it identifies the earlier block and explains how a revised head addresses the finding. A PR that cannot clear the block is closed.

### Challenge and submission

Add `Challenge.lean` and `Submission.lean` directly under the project directory.
Write the card's main theorems with explicit types and place all arguments in a
`∀` telescope after the colon. Each challenge proof is the term `sorry`.
In the submission replace each hole with a single identifier naming the
original theorem from another module in your project. Keep the rest of the
files byte-for-byte identical.

Import the common statement dependencies in both files. The narrow shared
imports can expose the original proof module, so the exercise asks the reader
to supply a proof even though the implementation already lives in the project.
The `challenge_pair` command gives each variant its own module namespace and
disables just Lean's proof-hole warning in the challenge. Use
`meta import LeanPoolLinters.Challenge` to load the command. The generated
public index imports the submission and leaves the exercise out of the
verified import graph.

Build both with Lake and run
`cd python && uv run python -m lean_pool.challenges --repo .. --project YourProject`.

## Dev setup

Requires Lean (via [`elan`](https://leanprover-community.github.io/install/), with the toolchain pinned in [`lean-toolchain`](lean-toolchain)) and Python 3.13+ with [`uv`](https://docs.astral.sh/uv/).

```bash
make setup            # pull Mathlib oleans, build the whole pool (~1.5h), install Python tooling
cd python && uv sync  # Python tooling only; add `--group test` for pytest
```

`make setup` builds every project in the pool, which takes about 1.5 hours from cold. **You almost never need that.** The projects are independent — none imports another — so to work on one project you only need Mathlib's prebuilt oleans plus your own project:

```bash
lake exe cache get                # prebuilt Mathlib oleans (fast)
lake build LeanPool.YourProject   # builds only your project — minutes, not hours
# or: make build-project P=YourProject
```

On Linux x86_64, `scripts/lake-cache-get.sh LeanPool.YourProject` does both steps and downloads the pool modules that have not changed since the last daily publication from `main`, instead of compiling them. Without a target it downloads the whole pool (about 7 GB), so that `lake build` compiles only what you changed. A full build then unpacks to about 130 GB. No account is needed.

The whole-library checks (`lake exe runLinter LeanPool`, `lake exe lint-style LeanPool`, the quality checker) do need the full pool built, but CI runs them on your PR — you don't have to reproduce them locally.

## Pull requests

- **Contribute Lean code.** Pull requests must add a regular `.lean` file or change the contents of one. `Vilin97` can also open pull requests for repository maintenance.

- **Don't mix content and non-content changes.** A content PR may modify **only** `LeanPool/**/*.lean`, `LeanPool/projects/<slug>.yaml`, and `LeanPool/<YourProject>/formalization.yaml`. Infra / CI / tooling / doc changes may touch other files, but must not be bundled with content. This is enforced by [`content-pr-guard.yml`](.github/workflows/content-pr-guard.yml).
- **Never change the checks or gates.** Do not modify `.github/workflows/`, `.github/CODE_QUALITY.md`, `python/lean_pool/quality.py`, `scripts/nolints-style.txt`, the `[leanOptions]`/lint settings in `lakefile.toml`, or any other CI step or linter config — and do not add a waiver of any kind (a `size-limit-ok` comment, a `nolints-style.txt` entry, `set_option linter.X false`, etc.) — unless explicitly asked. If a check fails, fix the code, not the check. This applies to everyone, and especially to AI agents.
- **Branches.** `yourname/description` for solo work; `feature/`/`fix/` prefixes when shared. Open PRs early (draft + `WIP` is fine) and use `Closes #123` to link issues.
- **Stale PRs.** A PR open for 7 days is labelled `stale`; one open for 21 days (and labelled for at least 7) is closed automatically by [`stale.yml`](.github/workflows/stale.yml). The `pinned` label exempts a PR.

## Linting and testing

**Lean.** CI runs `lake exe mk_all --check`, `lake build LeanPool`, `lake exe runLinter` and `lake exe lint-style` on `LeanPool`, the quality checker (see [`lean_action_ci.yml`](.github/workflows/lean_action_ci.yml)). Conventions live in [`.github/CODE_QUALITY.md`](.github/CODE_QUALITY.md).

Warnings are not allowed. `lakefile.toml` sets `warningAsError = true`, so any warning (an unused variable, a deprecated lemma, a linter hit) fails `lake build` on your machine just as it does in CI. Fix the code; suppressing the warning is not allowed either.

Every file has a build-time budget. Any file you add or modify must build in under 600 seconds on CI, and CI stops any single Lean process after 60 minutes. Split slow files or make their proofs cheaper; the advisory `/profile` report shows where the time goes.

Every new file also has a memory budget. CI compiles four files at once on a 16 GB runner, so it stops the compiler of any file your PR adds once it holds more than 3 GiB of memory. If the runner still runs short, CI stops the compiler holding the most and names the files that were compiling. Split such a file, or make its proofs or certificates cheaper to check. To measure a file yourself, read `RssAnon` in `/proc/<pid>/status` while `lean` compiles it.

**Python.** From `python/`: `uv run ruff check`, `uv run ruff format`, and `uv run --group test pytest`.

## Coding guidelines

- **Naming.** Full words, not abbreviations (`configuration`, not `config`).
- **Comments.** Only when the *why* is non-obvious; don't restate what the code does.
- **Functions.** Keep bodies under ~40 lines; write self-documenting code.
- **Logging.** Use loggers in library code; CLI entry points may print user-facing output.
- **Python.** Absolute imports at the top of the file; modern type hints (`|`, built-in `list`/`dict`); module-level and Google-style function docstrings.
- **Lean.** See [`.github/CODE_QUALITY.md`](.github/CODE_QUALITY.md).

## Formalization metadata

Put a `formalization.yaml` at the top level of the project's directory using the
[formalization.yaml v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/tree/99c678e569c7c4c0772db297c5ddd5e4c9b6322e)
used by Palomar. From the repository root, run
`PYTHONPATH=python uv run --project python --locked python -m lean_pool.formalization --initialize`
to fill missing files from their project cards. Review the sources, contributor credits,
automation, and review status before committing. CI requires and validates each project's file.
Keep the declaration names in `status.main_results` in sync with the project card.
Individual results can carry additional annotations.
