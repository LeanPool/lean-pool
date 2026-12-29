# Lean and documentation CI performance

The September 17 investigation found two recurring costs: exposition extraction
ran for 137–146 minutes on every run, and evicted documentation checkpoints added
about 88 minutes for Mathlib and 94–101 minutes for pool documentation data.
Two per-commit Lean caches were about 5 GiB each against a 10 GB cache limit.
HTML rendering itself took about four minutes.

Examples: [warm main run](https://github.com/LeanPool/lean-pool/actions/runs/35231792853),
[cold main run](https://github.com/LeanPool/lean-pool/actions/runs/35253856245),
[project PR run](https://github.com/LeanPool/lean-pool/actions/runs/35263858983).

## Cache ownership

Lean CI saves the toolchain and pinned dependencies under `LeanDependencies-v1`,
keyed by OS, toolchain, and dependency manifest. The separate `LeanPoolBuild-v1`
cache contains only `.lake/build`, with the build configuration and commit in
its key. All consumers use the same paths and compatibility keys. Preflight and
Mathlib documentation restore only dependencies. Existing `Lake-` caches expire
normally; the first run after this migration must seed the new namespaces.

### Slim Lake setup files

Before compiling a module, Lake writes `.lake/build/ir/<Module>.setup.json` for
`lean --setup`. Its `importArts` field lists the absolute artifact paths of every
transitive import, so a module that imports Mathlib carries about 3,000 entries
(about 1.6 MB). On November 14, 2026 these files were 46 GB of a 69 GB pool build.
Every job wrote them out on cache restore, hauled them through cache saves and
artifact uploads, and JSON-parsed them during the lint and quality steps, where
that parsing accounted for most of their time.

Lake never reads a setup file back; it rewrites one when it recompiles that
module. The only readers, `validation_cache` and the exposition extractor, use
just the `importArts` keys that name a `LeanPool` module or a Lean source in the
checkout, never the artifact paths. So every CI build step is followed by
`python3 -m lean_pool.slim_setup`, which keeps only those names, with empty
artifact lists, and preserves
modification times, so shard packaging still ships only fresh files.

### Incremental PR pushes

Until November 2026 every run recompiled every file a PR changed relative to
main, to time it against the 600 s limit. A PR that adds a 1,300-file project
therefore recompiled all of it (about 38 minutes on a 4-vCPU runner) on each
push, in the merge queue, and again on main, even when a push edited a handful
of files.

Now `build_time_limits check` writes a `<Module>.timing.json` receipt beside each
changed module's output, bound to a hash of its `.olean` files, and `prepare`
only invalidates changed modules without a matching receipt. A receipt without
its `.olean` matches nothing. Receipts travel with every artifact that carries
the outputs themselves, so assembly checks every changed module too: it reuses
what the shards delivered and times whatever it has to compile itself. `ci_pr_build` restores
the unchanged-source modules of the PR's newest successful run, so a later push
compiles only what it edited and whatever Lake's traces say depends on it.

The plan and the build-time gate also measure a PR's changes from the tested
merge commit's first parent. The event's `base.sha` can trail main by days,
which made every project merged since look changed and be rebuilt.

### Validation in shards

Lint and the quality audits reuse per-project pass receipts, so an ordinary PR
validates only the project it touches. A change to any checker input (the
workflow, `validation_cache.py`, `quality.py`, the no-lint lists, the pins)
invalidates every receipt. One job then linted the pool for about 36 minutes and
audited it for about 68, one project at a time.

In-job concurrency does not fix that: PR #785 measured that a single lint
process already saturates a 4-vCPU runner. Instead the planner now shards the
whole pool when checker inputs change, even with a warm build cache, and every
shard job lints and audits the projects it built
(`python -m lean_pool.shard_validation --units ...`). Shards upload only their pass receipts.
`finalize` merges them (`validation_cache merge`) and then runs the unchanged
Lint and quality steps, which recompute every fingerprint, reuse matching passes,
and run anything a shard did not pass. A shard's validation step can therefore
neither fail nor pass the run by itself.

File count asks for at most 14 shards (`MAX_SHARDS`). Predicted cost raises the
number: one shard for every 12 hours of module build time (`SHARD_SECONDS`), up
to 40 (`SHARD_LIMIT`). Costs are the elapsed build times of the modules, summed;
a four-core runner gets through about 3.7 hours of them in an hour. Fourteen
shards balanced to the costliest project had each come to 19.7 such hours by
December 29, 2026: about 5 h 15 min of compilation in a job that ends after six
hours.

### Shards that run out of time

A job that reaches six hours is cancelled and keeps nothing it has not uploaded.
Three projects each took a job of their own when they were imported
(SandierSerfaty 5 h 42 min, ErdosNesetril 5 h 56 min, YuHalfStability 4 h 59 min),
so a cold shard that holds one of them has minutes to spare.

A shard therefore stops its build 310 minutes after the job started
(`build_time_limits watch --deadline`, exit status 75). That is not a failure.
The shard checks what it compiled as usual (warnings, the per-file time limit),
uploads it, and skips its own lint and audit. `finalize` compiles the files that
are left under its own warning gate, and its `check` covers every changed file,
so nothing passes untimed. A shard that finishes late bounds its validation at
345 minutes; passes are saved only when validation ends, so `finalize` redoes
what was cut off.

`finalize` is one job. It can finish a few shards that ran out of time, not a
pool that is too slow everywhere: that is what the shard count is for.

### Changes the Lean jobs never read

Until December 28, 2026 only an exact README-only change skipped the Lean jobs.
[PR 1741](https://github.com/LeanPool/lean-pool/pull/1741) changed review
prompts and review tooling, and its job still restored the 31.6 GB build archive
and validated the pool for about 40 minutes.

Pull requests and warm merge groups can skip the Lean jobs when all changed
files are root or `.github` Markdown, `NOTICE`, other workflows, or explicitly
listed review tooling. For review tooling, the planner checks static dependencies
from the Lean workflow, actions, and build scripts. Other Python files require a
build, including helpers loaded dynamically. Python CI and Workflow Lint still
run.

A push to main usually builds because it replaces a pending main run. A cold
merge group builds even for a README-only change, so main can restore its build
after a toolchain bump. Lean CI uses Exposition Verify's event-base comparison
to detect when it needs to publish a PR artifact. The tested merge commit's
first-parent diff still determines what Lean CI builds and validates.

### Reading the pool once

An ordinary run then spent 43 minutes with one file to compile
([job](https://github.com/LeanPool/lean-pool/actions/runs/52401642884/job/162092195381)).
Two steps read more than they needed:

- `setup-uv` looked for `pyproject.toml` and `uv.lock` in the whole restored
  build, for 3 minutes 14 seconds. `cache-dependency-glob` now names both files.
- The quality checker's text checks took 8 minutes 25 seconds on 3.5 GB of
  sources. Each check read and stripped every file again, and tried one large
  regular expression on every line. One pass per file now serves all of them, on
  every core, and a pattern runs only on lines that contain its plain-text
  literals.

Challenge validation took 6 minutes 46 seconds with 712 of 713 pairs cached.
Challenge receipts still hash the compiled bytes that Lean can load, so restoring
different bytes invalidates a cached pass even when a Lake sidecar is unchanged.

Documentation retains its separate, integrity-checked SQLite checkpoints. They
still depend on available cache capacity; this change reduces duplicate data
instead of changing the repository's paid storage limit.

## Reusing the current CI build

Main keeps the pool build in the `LeanPoolBuild` cache it saves when a run
ends. Daily documentation checks for the exact compiled-source cache in its
shared preparation job. On a miss, it looks up the Lean CI run for the exact
head SHA and waits up to two hours for it to end. The documentation and
exposition jobs then restore the cache within their own time budgets.
Until 2026-12-10 main also published the build as a `lean-pool-build`
artifact earlier in the run. Two archives beside a 73 GiB build left 9 GiB
of the runner's disk.

After compilation, a pull request that needs minimal-file verification
publishes a `lean-pool-build` artifact with only its own projects, and a cold
merge-queue build publishes the full build for main to restore. Consumers
verify a manifest containing the Git tree and build-input hashes before
installing either. The tree comparison also distinguishes different PR merge
bases.

No matching run, a run that outlasts the wait, missing/expired artifacts, API
failures, or a mismatched tree fall back to the nearest cached build and the
regular Lake build. Documentation still invokes Lake, which checks traces and
builds any missing targets. Exposition can start after preflight without
waiting for Mathlib's unrelated docInfo database. The existing warning, lint,
quality, minimal-file, and documentation validation steps remain.

Every job restores the pool build before the Lean dependencies, and main
deletes the dependencies before it saves the pool build: the toolchain and the
compiled packages take about 15 GiB, and the archive of the build is written
beside the build. Workflow Lint (`lean_pool.workflow_disk`) checks both.

The build itself outgrows the runner's 145 GiB disk: it was 62 GiB on
2026-12-09 and 79 GiB two days later. Since then the `free-disk-space` action
creates a btrfs filesystem with zstd compression in a sparse file and mounts
it at `.lake`, before the first cache restore. In two jobs of run 48872925811
that differed only in this, the 79 GiB build and the dependencies left 101 GiB
of the disk free where the plain disk had 30. The restore step took 489
seconds against 624, the build that followed 730 against 848, and reading and
compressing the build as a cache save does 222 against 386; Lake recompiled
no pool module in either. The caches keep their format: a restore unpacks
into the filesystem and a save reads from it, so a job with and a job without
it can share a cache. Hard links and renames between the build and the
staging directories beside it stay inside one filesystem.
Workflow Lint requires the mount, from the action or an exact inline copy of
its script, before every restore of the pool build.
`report-disk-headroom` prints what the filesystem holds when a job ends.

## Incremental exposition extraction

`lake env bash scripts/exposition/extract-all.sh` still runs each project in its
own Lean environment to preserve parser/notation isolation. Outputs are cached
under `.lake/exposition-cache/v1/<project>/<fingerprint>/`. Each key covers:

- All Lean sources under the project, including its entry module.
- Local transitive imports from the entry module's Lake `.setup.json` inventory.
- The toolchain, dependency manifest, Lake configuration, extractor, and driver.

Run after `lake build LeanPool` so compiler inventories reflect the current
source tree. A missing or malformed inventory conservatively hashes the entire
pool. Both JSONL files must pass validation before publication, and their hashes
are checked on reuse. Changed projects are extracted again; deleted projects
are omitted when the outputs are assembled in sorted project order. Obsolete
project generations are removed before saving the CI cache.

To bypass cached results for a comparison:

```sh
lake env bash scripts/exposition/extract-all.sh fresh-dump.jsonl fresh-commands.jsonl --refresh
```

CI uploads `exposition-extraction-diagnostics`, containing per-project wall times,
cache-hit flags, and extraction logs. Local timings are in
`.lake/exposition-timings.json`; failed process logs are retained next to the
project's cache generations. This makes cold-run hotspots measurable without
changing extraction semantics.

By default every project must be extracted, with no time limit; the
verification workflow runs this way. `--project-seconds` (or
`EXTRACT_PROJECT_SECONDS`) sets a positive, finite limit for one Lean process.
`--max-omitted` (or `EXTRACT_MAX_OMITTED`) lets daily publication omit a limited
number of projects that time out or return unusable output after a successful
Lean exit. Their records are excluded from both assembled streams, including
records produced by a successful transitive importer. Each omission appears
in the run warnings and in the `failed` timings, and is retried on the next run.
A nonzero Lean exit fails the run because the status alone cannot distinguish
a project error from an extractor I/O error. Strict verification requires every
project to succeed.

The daily publisher sets a two-hour project limit and uses two workers. On a
warm run, three stalled projects can occupy two two-hour groups; a cold run
also has to extract the rest of the pool. On December 28, setup took 21 minutes
and cancelled extraction was followed by a one-minute cache save. The successful
December 22 job used roughly 17 minutes after extraction for cache saving, site
generation, and uploads. The 330-minute job ends extraction by minute 285 from
the start of its steps, with setup counted against that budget. If this deadline
expires, the job saves completed generations for the next run and leaves the
deployed site online. [December 28 job](https://github.com/LeanPool/lean-pool/actions/runs/52208052149/job/161445766033)
[December 22 job](https://github.com/LeanPool/lean-pool/actions/runs/50952122729/job/157294482118)

The local SumDifferenceExponent smoke test produced identical SHA-256 hashes
for both output files on cold extraction, cache reuse, and forced refresh.
Cache reuse took under a millisecond, versus 5–13 seconds for extraction on that
machine. This is a small-project correctness check, not a whole-pool timing claim.
Measure full-run savings after the main-branch extraction cache has been seeded.

## Pull-request scheduling and project validation

Pull requests retain the required `Documentation preflight` check, including
workspace compatibility and generated-root checks. Full exposition/doc-gen
jobs run on main; use the Documentation workflow's `preview` input to generate
branch artifacts on demand. Branch previews never deploy production Pages.
Ordinary PR builds no longer package the large documentation build artifact.

After compilation, Lean CI partitions every pool source into project units,
including the root, nested files and unregistered modules. Declaration
lint, axiom audits and option-backdoor audits import all owned modules; each
compiled declaration is checked in its owning unit. Registry declarations use
separate per-entry receipts. Static checks (registry/card consistency,
reachability, forbidden constructs, size limits and Lake options), text style
and lint still run every time.

`.lake/validation-cache/v1/passes.json` contains successful receipts keyed by
source contents, each module's transitive compiler import inventory, toolchain,
dependency pins, build options and checker code. Missing import inventories
conservatively hash all local Lean sources. Changes to a project's registry
entry invalidate its declaration check without invalidating sibling projects.
Adding, deleting or editing modules changes the validation coverage. Failed
checks never publish receipts. A registry-only rebase can therefore reuse
proof validation while still checking the registry and generated cards.

Actions saves the small receipt cache after all gates pass. PR cache scope is
`refs/pull/<n>/merge`, so a PR can reuse its previous validation across rebases,
but main and other PRs cannot consume its receipts. Main receipts are available
to all branches. The first run after shipping, a toolchain bump or a checker
change remains cold; subsequent runs should avoid validating unchanged projects.

To bypass receipts for comparison, from `python/`:

```sh
uv run python -m lean_pool.validation_cache lint --repo .. --refresh
uv run python -m lean_pool.validation_cache quality --repo .. --refresh
```

This does not eliminate GitHub's strict up-to-date check requirement or registry
merge conflicts. CI still runs for a new merge result, with compilation handled
by Lake's existing incremental build cache and validation reused by content.
