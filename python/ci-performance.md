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
keyed by OS, toolchain, and dependency manifest. The separate `LeanPoolBuild-v2`
cache contains only `.lake/build`, as one filesystem image, with the build
configuration and commit in its key. All consumers use the same paths and
compatibility keys. Preflight and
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
validates only the project it touches. A change to any checker input
(`validation_cache.py`, `quality.py`, the no-lint lists, the pins) invalidates
every receipt. One job then linted the pool for about 36 minutes and audited it
for about 68, one project at a time.

In-job concurrency does not fix that: PR #785 measured that a single lint
process already saturates a 4-vCPU runner. Instead the planner shards the whole
pool when most receipts are void, even with a warm build cache, and every
shard job lints and audits the projects it built
(`python -m lean_pool.shard_validation --units ...`). Shards upload only their pass receipts.
`finalize` merges them (`validation_cache merge`) and then runs the unchanged
Lint and quality steps, which recompute every fingerprint, reuse matching passes,
and run anything a shard did not pass. A shard's validation step can therefore
neither fail nor pass the run by itself.

### Which saved results still count

Until December 29, 2026 the planner sharded the validation when the run's own
diff touched a checker input. That missed the runs behind such a merge: until
main has validated the pool with the new checkers, about 105 minutes, no saved
result counts, yet a queued project PR changes no checker. Two merge groups in a
row then linted the whole pool in one job, for over 75 minutes each before they
were cancelled.

Every receipt now names the checkers that produced it (`checker_digest`). The
plan job gathers the receipts that the validating job will find and counts the
projects without a pass from the current checkers; above a quarter of the pool
(`UNVALIDATED_SHARE`) it shards. The fingerprint alone still decides whether a
receipt is reused, so a wrong count costs time, never a check.

The same count works in the other direction. A pull request that edits a checker
validates the pool once. Its queue group and main's run afterwards find those
results, so they no longer shard and validate everything two more times. A group
stacked on another one also reads the results of the pull requests ahead of it
(`receipts_base`).

The workflow file is no longer a checker input. It was the most frequent reason
for a full validation, and it only starts the commands: what decides a verdict is
in the checkers, the pins and the sources, all of which are fingerprinted.
`test_the_workflow_sets_nothing_that_a_check_reads` fails if a step passes a
check anything else. A pull request that edits the workflow builds its two
cheapest projects in shards, so that both the sharded and the single-job path run
before it lands.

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

### Projects too large for one job

A shard used to build whole projects, so one project's compile time was a floor for
the run. On December 29, 2026 six projects needed more than a job's share of 12
hours of summed file times (about 3 hours 15 minutes on a runner). SandierSerfaty,
the slowest, takes 326 minutes on one runner, and a job stops building after 310.
A pull request for one project ran in a single job whatever it cost: the import of
ErdosNesetril took 355 of the 360 minutes a job may last.

The planner now divides such a project (`lean_pool.project_split`). A part is a set
of modules closed under imports, so a shard can build it alone. Modules that two
parts import are compiled twice. The few that need most of the project, such as its
index, are left to `finalize`. The number of parts follows from the times and the
imports of the tree at hand, so there is no list of large projects to maintain. A
project whose modules form one long chain of imports stays whole, because more
runners would not make it faster.

| Project | One job | Slowest part + rest in `finalize` | Compiled twice |
|---|---|---|---|
| SandierSerfaty | 326 min | 165 min | 1% |
| ErdosNesetril | 299 min | 191 min | 23% |
| YuHalfStability | 265 min | 133 min | 1% |
| AtiyahSinger (chain of 177 min) | 214 min | 177 min | 43% |
| Freely290 | 210 min | 121 min | 14% |
| TernaryGoldbach | 199 min | 104 min | 0% |

What all divided projects leave over is compiled in the one `finalize` job, after the
slowest shard, so it adds up. The planner therefore chooses the divisions together
(`_worth_dividing`): it minimizes the slowest job plus everything left over, and keeps
a project whole when the build waits that long for another job anyway. Judged one by
one, the v4.37.0 bump's projects would have left 201 minutes of compiling to
`finalize` when only their totals were known; chosen together they leave 25.

Projects that import each other had a hidden cost too. A shard compiles what its
projects import from other shards, and the planner did not count that:
TernaryGoldbachCompletion has 6 hours of files, but imports another 12 hours' worth.
Its shard was planned at 11 hours and would have taken 24, or 384 minutes. Projects
that share more than 10 minutes of files are now planned as one item, which is
divided when it is too large. For the pool of that day (265 hours) this gives 22
shards of 188 minutes each, where the old plan had 19 with up to 384.

These are predictions from the file times of CI runs. One division was measured:
BlaschkeLebesgue, 119 minutes of file times, forced into two parts. They compiled for
11 and 20 minutes (runs
[52650437988](https://github.com/LeanPool/lean-pool/actions/runs/52650437988) and
[52657394637](https://github.com/LeanPool/lean-pool/actions/runs/52657394637)), and
`finalize` compiled the 23 files left, none of them again. Compiling a
module twice is safe: in the last cold run
([46969653516](https://github.com/LeanPool/lean-pool/actions/runs/46969653516)) two
shards each compiled 3,088 modules, and `finalize` compiled nothing again.

- *Pull requests.* A change is sharded when the files it makes Lake compile, the
  changed ones and all that import them, need more than a job's share. An edit near
  the end of a large project therefore still runs in one job. A new project has no
  times, so it counts at four times what its size suggests.
- *Validation.* No shard has all of a divided project. `finalize` lints and audits it.
- *Module lists.* `plan` uploads one list per shard as `ci-shard-modules`, because
  thousands of names do not fit into the job matrix.

### Where the build times come from

After every build, `lean_pool.build_times record` writes each compiled module's time
beside its outputs. Whatever hands on the outputs hands on the times: a shard to
`finalize`, a pull request to the queue, the queue to main. Main then collects the
times of the whole pool into one small cache, `LeanBuildTimes-v1`, which `plan`
reads. A merged change thus updates the times of the files it compiled, and nobody
has to run a script. The weekly source profile was no substitute: it lags by a week,
and its times were off by 1.27 times at the median, against 1.11 times between two
runners of the same run.

Times only balance the shards. If they are missing or wrong, a shard takes longer
than planned, stops at 310 minutes, and `finalize` compiles the rest. A module
without a time gets an equal share of its project's cost, which comes from the
project's other modules, else from `scripts/ci/build-costs.json`, now only a
fallback, else from the project's size. Equal shares divide projects better than
shares by file size do: with the project's total known but no file's, SandierSerfaty
takes 167 minutes divided equally, against 325 by size and 165 with real times.

### Cold runs in the merge queue

The queue drops a group whose checks take more than 360 minutes in all, the
longest GitHub allows. After a toolchain bump there is no pool build to restore,
so a queue run repeated the PR's whole build: at least 4 h 34 min for the slowest
shard on 2026-12-29, before assembly.

The shards of a queue run now restore what the green runs of the queued PRs
compiled (`queue_build`, as `build` and `finalize` already did). The v4.37.0 bump
changes 551 of 672 projects, which hold 98% of the predicted compile time.
Lake checks every restored file against its inputs, and every check still runs.
This needs the PR's artifact `rebase-project-build`, and the same pinned inputs as
in its last green run. A project of the PR may have changed on main since: its
edited files and those that import them are compiled again. Until December 30, 2026
one such edit made the queue discard the PR's whole build.

That artifact has 37 GB after a bump: 1.4 million files of more than 83 GB. The
first restore of one, on December 30, 2026, took 30 minutes where it worked, and
12 of 22 shards gave up on the download after its limit of ten minutes and compiled
everything. It was one request, for a zip archive that stayed on the disk beside
the file inside it, and Python read that file twice. `rebase_fastpath` now uses the
downloader of the pool build image (see below) and reads the archive once, while
`pigz` decompresses it. A shard unpacks only what it builds and what that imports
(`--projects`). On three runners with the same 37 GB:

| | Restore |
|---|---|
| TernaryGoldbachCompletion, 24 CPU hours to compile | 9 min 54 s |
| 43 small projects | 8 min 16 s |
| All 551 projects, as in `finalize` | 20 min 28 s |

Lake then compiled no file of TernaryGoldbachCompletion again. The download took about three of these minutes, and decompressing most of the
others. `finalize` unpacks the PR's build before the shards' outputs, which are
newer where an import has changed.

Tau Ceti is not in Mathlib's cache. Cold jobs compiled it from source: 16 minutes
a shard on average, 50 at worst, and again in assembly. The `fetch-tau-ceti`
action lets Lake download it from the cache that Tau Ceti publishes for its tags
(Lean v4.37.0 and later). The 4,284 modules that the bump imports took 1 min 22 s
on four cores, and none was compiled. A module whose download fails is compiled.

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
after a toolchain bump. The tested merge commit's first-parent diff determines
what Lean CI builds and validates, and whether Exposition Verify runs in full.
Lean CI also compares with the event's base when it decides whether to publish a
PR artifact, so it can publish one that Exposition Verify does not need.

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
The bytes, the sources and the import inventories behind the receipts are now
read on every core before the checks start. On the whole pool that takes 23
seconds instead of 58 for lint and 115 instead of 236 for the challenge pairs,
with the same fingerprints
([run](https://github.com/LeanPool/lean-pool/actions/runs/52421423531)).

The receipts were stored only in the pool build cache, which main saves when a
Lean source has changed. #1745 changed the workflow, which voids every receipt, and
no Lean source: main validated all 716 pairs, could not save the passes, and each
later run validated them again, for about 15 minutes more. They are now also stored
beside the lint and quality receipts, which every run saves.

Main cannot read a queue run's cache, and the artifact that carries the queue's
receipts to it held only those of lint and quality. After #1767 changed the
checkers, the queue run reused all 672 pairs, but main validated them again, for 24
of its 44 minutes
([run](https://github.com/LeanPool/lean-pool/actions/runs/52617046028)). The artifact
now holds the pairs' receipts as well.

### Pull requests that change a few projects

Most pull requests add or edit one project. Their job still restored the whole
pool build, 128 GB of files from a 31.6 GB archive, in about eleven minutes, and
then replayed and read all of it.

Such a pull request now runs in the `projects` mode. The planner
(`affected_projects`) takes the changed projects and every project that imports
them, and predicts what it would cost to compile them and their imports from
nothing. Up to 2400 CPU seconds of unchanged sources, ten minutes on a runner,
the job compiles them instead of restoring the pool. That covers 88% of the
projects, and every new one.

Each check still runs. The text and registry checks read the whole pool.
`lint-style` runs as in the other modes. Lint, the audits and the challenge check
run for the affected projects (`--units`), and receipts of the others are carried
over unread.

On December 29, 2026 the job took 5 minutes 54 seconds for RowlandPrimes, 6
minutes 42 seconds for RegularTilings, and 6 minutes 25 seconds for
C19LightDeflection with the five projects it imports
([run](https://github.com/LeanPool/lean-pool/actions/runs/52421060250)). About a
minute of each was disk cleanup, which the job no longer needs.

### Queue groups that change a few projects

The merge queue went on checking the whole pool for each of these pull requests:
45 to 50 minutes in the median of the days before December 29, 2026, and 24 on that
day with the checks' results reused. That time grows with the pool, and it repeats
known results. No module imports the whole pool, so a project's result depends on
its own sources, those of its imports, the pins and the checkers.

A queue group therefore uses the `projects` mode too (`checks_projects_alone`). Its
diff starts at the group ahead of it, or at main. Every project outside the affected
ones has the same inputs there, and passed. The argument has three conditions:

- *All groups ahead pass first.* The queue's grouping strategy is `ALLGREEN`.
- *Main is green.* `main_status` reads the newest verdict of main's own run, which
  still builds and checks the whole pool after each merge. After a failure there,
  every group checks the whole pool again until main has recovered.
- *Only pool content changed.* Pins, checkers, scripts and the workflow affect every
  project, so such a group builds or replays the pool as before. So does a cold
  group, because main takes over its build.

Between December 19 and 29, 235 merges changed only pool content. Of these, 50
touched projects that have since been removed, so their cost is unknown. Of the
other 185, 150 would have qualified, and the rest need imports that cost over 2400
CPU seconds.

Merges now arrive faster than main can check them, and a new push replaces main's
waiting run. A run of main therefore picks up the compiled projects and the results
of every queue group since main's last success (`queue_build --event push`), not only
those of the newest. Without that, one merge right behind a checker change would
make main check the whole pool again.

### Work beside the restore

Deleting unused runner software took 45 to 169 seconds before each restore. It
now runs in the background, because a runner starts with about 85 GiB free and
the deletions end before the archive is downloaded. Cleanup and restore together
took 826 and 1103 seconds one after the other, and 709 and 988 seconds side by
side. The restores alone vary more than that between runners, by 300 seconds in
these four jobs, so the time of the deletions themselves is the better estimate.

### The pool build as one file

A restore spent two to three minutes on the download and seven to eight on
creating two million files. A job already keeps `.lake` on a btrfs filesystem in
one file (see below), so main now saves that file (`save-pool-build`) and
`restore-pool-build` mounts it in place of the empty one.

The Actions cache is a poor place for it. `actions/cache` writes what it
downloads to the disk and then unpacks it to the disk again. All its requests use
one link that expires after ten minutes, which a slow runner needs longer than.
So the file is an uncompressed workflow artifact, and `fetch.py` reads ranges of
it in parallel, straight into place, with a new link when the old one ages. The
cache keeps the number of the artifact under the key of the build: lookups by
prefix, the trust in main's entries only and pruning work as before.

Six runners fetched the whole build in one run
([run](https://github.com/LeanPool/lean-pool/actions/runs/52597565824)), after a
seventh had restored the archive of files that main saves today:

| | Restore |
|---|---|
| Archive of files (31.6 GB) | 1002 s |
| Image in an artifact (40.9 GB), eastus | 102, 102 s |
| Image in an artifact, other regions | 192, 202, 203, 203 s |
| Image in the cache, on four earlier runners | 161 s less than the archive, on average |

The network sets the pace: 8, 16 and 32 requests at once were equally fast. A scrub
found every block of the six copies intact. Writing the image took 12 seconds and
the upload 343, on main only. The build no longer counts against the cache limit.
Cache maintenance deletes an image together with the cache entry that names it,
and GitHub deletes it after 30 days otherwise.

A few things did not help. Eight smaller archives unpacked four at a time took 385
to 502 seconds, and a squashfs image was not finished after 100 minutes.

`restore-pool-build` falls back to an archive (`LeanPoolBuild-v1`) while main has
saved no image. The last archive is kept until `exposition-verify.yml` reads images
too. The archives and the fallback, there and in `proof-profile.yml`, can then go.

The Lean dependencies stay in an archive. A read-only squashfs image of the same
files restored in 13 to 76 seconds instead of 73 to 91, depending on how far the
runner is from the artifact storage. But the first build then reads Mathlib from the
compressed image. Counting that build, the image took 91 to 123 seconds and the
archive 112 to 159, about 30 seconds less on average, which does not pay for a second
format.

### Packing and checkout

Packing the projects of a pull request walked the whole build output, for 80 to
96 seconds. It now visits only those projects.

`actions/checkout` fetches every branch when it is asked for all history, and the
repository has over 1,100. The jobs that need history ask for a depth that no
history reaches, `2147483647`, which Git reads as "all". They get the complete
history of the commit under test and no other branch. On December 29, 2026, on an
Azure machine, that took 33 to 38 seconds instead of 64 to 67. Older commits that a
step compares with are in that history, or the step fetches them by their ID.

Fetching less history than that does not help: one commit took 37 to 39 seconds,
because GitHub then has to pack its files anew. A fetch without old file contents
took one second, and writing the files then 63 to 69 instead of 15.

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
no pool module in either. Hard links and renames between the build and the
staging directories beside it stay inside one filesystem. Since December 29,
2026 the pool build cache is that filesystem itself.
Workflow Lint requires the mount, from the action or an exact inline copy of
its script, before every restore of the pool build.
`report-disk-headroom` prints what the filesystem holds when a job ends.

## Incremental exposition extraction

`lake env bash scripts/exposition/extract-all.sh` still runs each project in its
own Lean environment to preserve parser/notation isolation. Outputs are cached
under `.lake/exposition-cache/v1/<project>/<fingerprint>/`. Each key covers:

- All Lean sources under the project, including its entry module.
- Local transitive imports from the entry module's Lake `.setup.json` inventory.
- The toolchain, dependency manifest, Lake configuration, and extractor.
- The driver's version, `DRIVER_DIGEST` in `extract.py`. Editing the driver keeps the
  saved outputs, unless the edit also changes this value.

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

## Exposition verification

`Verify minimal Lean files` compiles the minimal file of every main declaration.
Until December 29, 2026 one job did all of it. The
[last such run](https://github.com/LeanPool/lean-pool/actions/runs/52410300042)
took 5 hours 35 minutes for 3,595 files: 43 minutes to generate the site data,
then 4 hours 24 minutes to assemble the files one after another and compile them
two at a time. The merge queue then did the same again.

The work is now split over three jobs:

- `prepare` generates the site, assembles every file, and plans the shards. It
  is the only job that restores the pool build.
- `compile` runs up to ten shards of about equal predicted time. The files
  import Mathlib and other dependencies but no pool module, so a shard restores
  only the Lean dependencies. A file's last compile time predicts its next one;
  a new file's size does.
- `verify` keeps the required check's name. It lists the registry's main
  declarations itself and fails unless the plan and the shards' reports cover
  each of them exactly once. It also fails if an earlier job failed, was
  cancelled, or was skipped while there were files to compile.

A file keeps its earlier outcome, passed or failed, while its text, the
toolchain, `lake-manifest.json`, `lakefile.toml`, and
`python/lean_pool/exposition/minimal_compile.py` stay the same. The commit named
in the file's comment does not count. Timeouts, killed compilers, and import
errors are never kept, and a file that imports `LeanPoolLinters` is always
compiled. The weekly run on main compiles everything and saves the outcomes in
the Actions cache, where pull requests find them. The merge queue cannot read a
pull request's cache, so every run also uploads the `exposition-verify-receipts`
artifact, and the queue reads those of the pull requests that it merges.

Two single-threaded steps before the compilation became faster without changing
their output, measured on another machine:

- The builder tried each identifier with every namespace that any earlier
  module had opened, and listed a namespace once for each module that opened it.
  Listing it once took all 3,619 files of the site from 8,047 to 682 seconds of
  processor time. All of them stayed byte-identical.
- The site generator walked every source one character at a time.
  `source_reader.py` skips to the next comment or string instead, which took a
  site of 92 projects from 353 to 215 seconds. It is separate from
  `source_text.py` because an edit to that file extracts every project again.

The site generator builds three projects at a time, the largest ones first.
ErdosNesetril holds a third of the pool's dependencies, so its own time and memory
set the limit. Measured on it alone, with the same output:

- Reading a statement went on through the proof after the statement had ended.
  Stopping there, and skipping to the next token that matters, took this step from
  202 to 5 seconds.
- Counting what each declaration depends on hands on only the cones that are not
  empty: from 118 to 32 seconds.
- One source file is in memory at a time instead of all of them, which lowered the
  peak from 9.6 to 6.1 GB. Three projects have to fit into a runner's 16 GB.

A sample of 240 files took 5 seconds of processor time per file to compile, so
the ten shards of a run that reuses nothing compile for about ten minutes each.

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
When a rebase uses a prior project build artifact, the combined checkout still
runs text style, declaration lint and compiled quality validation. Cached passes
are reused only where the current modules and their imports match the receipts.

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
