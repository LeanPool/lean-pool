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
**697** formalization projects · **56,366,882** lines of Lean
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
