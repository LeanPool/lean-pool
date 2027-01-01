# Daily documentation

API documentation and exposition publish through
[Daily documentation](../.github/workflows/docs-publish.yml), which runs only when
it is dispatched. A timer on the automation VM (`lean-pool-documentation.timer`)
dispatches it **daily at 18:15 America/Los_Angeles**. The workflow has no schedule
of its own, because GitHub starts this repository's scheduled workflows many hours
late (20 hours on December 2, 2026).
Maintainers can also dispatch that workflow manually. Publication never runs on a
PR, merge group or ordinary push. The independent `Documentation preflight`
check still validates workspace compatibility and generated indexes. On a change
to the toolchain, a dependency pin, `docbuild/` or the publisher it also compiles
the pinned doc-gen and publishes one small project with the commands of the daily
run, from analysis to the validated site (see [Toolchain upgrades](#toolchain-upgrades)).

A missed dispatch creates no workflow run, so it does not show under Actions. It
shows in three places: `lean-pool-documentation.service` is in the failed state on
the VM (after six attempts), the newest
[Daily documentation run](https://github.com/LeanPool/lean-pool/actions/workflows/docs-publish.yml)
is more than a day old, and [`/SOURCE_SHA`](https://leanpool.github.io/lean-pool/SOURCE_SHA)
names an old commit. To recover, dispatch the workflow on `main` from that Actions
page or with `gh workflow run docs-publish.yml --ref main`.

Each run uses one fixed Git revision. The previously published site stays online
until API documentation and exposition both pass validation. `/SOURCE_SHA` and
`/deployments/<commit>.txt` identify the published revision. A manual dispatch
on another branch produces build artifacts but cannot publish Pages.

Daily exposition may omit up to three projects that exceed the two-hour
per-project limit or return unusable output after Lean exits successfully.
Omitted projects are named in the run warnings and retried on the next run.
Their declarations and commands are withheld even when another project imports
them. A nonzero Lean exit or a publication-wide extraction deadline fails
the run and leaves the previous site online.

The 330-minute exposition job stops extraction by minute 285 from the start
of its steps. The remaining 45 minutes allow the runner to save completed
project generations and, on success, generate and upload the site. The
two-worker allowance assumes that most projects are already cached. A cold
run can require a retry with the saved generations.

## Incremental analysis

The pinned doc-gen fork implements interproject linking from upstream
[PR396](https://github.com/leanprover/doc-gen4/pull/396). Only `LeanPool` modules
receive full analysis and HTML pages. Mathlib and Lean references link to hosted
Mathlib documentation; Tau Ceti references link to its own documentation. These
sites may describe a different dependency revision, so declaration links use
their name resolver.

## Toolchain upgrades

A toolchain upgrade must select a doc-gen revision that compiles under the new
toolchain, as well as updating the nested manifest: set `rev` in
[`lakefile.toml`](lakefile.toml) to a commit of the fork's `interproject-linking`
branch that targets the new Lean version, and run `lake update doc-gen4` here.
The first publication on Lean 4.37 (January 1, 2027) failed because the
migration had kept a doc-gen that no longer compiled; the doc-gen that did
compile wrote its pages and its search link in a spelling the publisher did not
read.

`Documentation preflight` now finds both in the pull request. It builds the
pinned doc-gen, then keeps the smallest project that needs Mathlib alone in the
working tree (`python -m lean_pool.documentation sample` names it) and runs
`prepare`, `batch` and `render` on that pool of one project. A page or a search
link that the publisher cannot read fails there as it would in the daily run.
What the check cannot show is a problem that only a particular module has.

The runtime discovers every local module directly. It never modifies the empty
production `LeanPool.lean` or loads an import-all Lean environment. After local
analysis, it records external names from dependency environments and renders all
local module records directly from the database.

Eight sequential analysis stages each allow 210 minutes, including any
compilation, and are skipped once analysis is complete. A stage analyzes about
15,000 modules, so a restart of every project fits in one run up to about
120,000 modules; beyond that the run fails with its progress saved and the next
run resumes it. They restore the newest checkpoint compatible
with the toolchain, dependency and doc-gen pins. Lake first brings the compiled
pool and doc-gen's prerequisites up to date. Each module is then analyzed by its
own doc-gen process, four at a time, one project after another. doc-gen's
`docInfo` Lake facet is not used: Lake does not bound the analyzers it starts at
once, and every invocation reloads the pool's import graph.

The checkpoint records each completed project with a fingerprint of its sources
and Lake's content hashes of its compiled modules, including modules it imports
from other projects (read from Lake's per-module import inventories). For an
unfinished project it records the modules already analyzed. Unchanged projects
are not analyzed again, so a merge re-analyzes only the projects it touched and
their importers, and a pool option change re-analyzes only projects whose
compiled modules changed. Changes to the toolchain, dependency pins, doc-gen or
linking policy restart every project. Modules deleted from the pool are removed
from the database before analysis.

doc-gen replaces a module's records in one SQLite transaction, so an interrupted
analysis leaves that module's previous records and the database needs no
rollback. A stage withdraws the saved progress record before it prepares or
analyzes anything and rewrites it without the changed projects, so a failed
stage cannot leave an old completion record beside newer records. When its
allowance ends, it starts no further analyses and saves what finished. An analysis error, or one analysis running for 30 minutes, fails
the stage, which then saves no checkpoint. Every saved database passes SQLite
integrity and WAL checks. Checkpoint keys include the run, attempt and stage;
cache maintenance retains the latest saved main checkpoint.

If all eight allowances are used, the run reports failure and leaves the site
unchanged. The next daily or manually dispatched run resumes saved progress.
Repeated no-progress failures require diagnosis rather than repeated retries.

`docs-retry.yml` re-runs the failed jobs of a run on `main` once, because most
failures so far were GitHub errors that passed on a second attempt. A run whose
second attempt fails stays failed.

HTML rendering has its own job budget. It compiles the pool the same way first
and requires complete analysis for the same snapshot. Validation requires a page for every local module, rejects
accidentally rendered dependency trees and verifies the source marker when the
two sites are assembled. Announcement jobs continue to defer projects whose
published documentation is unavailable.

## Local commands

From the repository root, after fetching the compiled Lean artifacts:

```bash
export DOCGEN_LOCAL_MODULE_ROOTS=LeanPool
export DOCGEN_DEPS_DOCS_URL=https://leanprover-community.github.io/mathlib4_docs
export DOCGEN_DEPS_DOCS_URLS=TauCeti=https://taucetiproject.github.io/TauCeti/docs
PYTHONPATH=python python3 -m lean_pool.documentation prepare
PYTHONPATH=python python3 -m lean_pool.documentation batch --seconds 5400
PYTHONPATH=python python3 -m lean_pool.documentation render
```

Repeat `batch` until complete before running `render`. Preserve the whole
`docbuild/.lake/build` tree together: the progress file describes the SQLite
database beside it. Workflow artifacts retain analysis progress for diagnosis;
GitHub Actions reports publishing failures separately from PR validation.

## Rendering

doc-gen renders every page afresh from the complete analysis. The same step then
shortens the module pages
([`documentation_pages.py`](../python/lean_pool/documentation_pages.py)): links take
the shortest path to the same address, and quotes and end tags go where HTML does not
need them. The browser builds the same document from a shortened page. On the site of
December 29, 2026 this took 1.17 GB off 8.67 GB of pages. A page with markup the module
does not know stops the publication and is named in the error; extend the module's
grammar for it, with a test.

The search box, the instance lists, the "imported by" lists, `find/` and the 404 page
read one JSON file, `declarations/declaration-data.bmp`. On the same site it had 562
million characters, and Chrome allows 537 million in one string, so none of them worked
there. The render step replaces it by eight gzip parts, `declaration-data-0.json.gz` to
`declaration-data-7.json.gz`, 0.03 GB in total, and changes doc-gen's
`declaration-data.js` to merge them
([`documentation_search.py`](../python/lean_pool/documentation_search.py)). The script
must contain the replaced text exactly once: after a doc-gen update that rewrites it,
rendering stops until the module is adapted. The Documentation preflight checks the
pinned doc-gen for this, so such an update already fails in its pull request.

Last, the largest module pages are stored compressed, as many as it takes to bring the
documentation to `TARGET_BYTES`, 7 GB
([`documentation_compression.py`](../python/lean_pool/documentation_compression.py)).
Pages are taken by size, then by path, so the choice depends on nothing else. On the
site of December 29, 2026 these were 334 of 122,957 pages, all of 1.3 MB or more. The
log gives both numbers for each run. As the pool grows, smaller pages follow. With all
of them compressed, that site's documentation would take 1.15 GB.

`Module.html` is then a small page that fetches `Module.html.gz` from beside it and
writes it into the document. Address, fragment, `?jump=src`, search, instance lists and
the position on Back work as on any other page. Without JavaScript, or if the download
fails, the page keeps its title and links to the compressed file.

## Size limit

GitHub Pages refuses a site whose tar file is over 10 GB, and its error does not say how
large the site is. The `Check site size` step
([`pages_site.py`](../python/lean_pool/pages_site.py)) measures the tar file before the
upload. It fails above 10 GiB (10.74 GB) and warns from 90% of that, naming the largest
projects each time. GitHub does not document whether it counts in GB or GiB. The pinned
`actions/deploy-pages` suggests GiB: it calls 1,073,741,824 bytes "1 GB" (`ONE_GIGABYTE`
in `src/internal/deployment.js`). The README of `actions/upload-pages-artifact` calls
10GB an unofficial absolute maximum. If Pages refuses a site between 10.00 and 10.74 GB,
lower `LIMIT_BYTES` in `pages_site.py`.

## Re-running a deployment

Re-running the failed jobs of a run is safe, and
[Documentation retry](../.github/workflows/docs-retry.yml) does it once by itself. The
deployment job assembles and uploads the site again from the artifacts that the earlier
attempt's jobs saved. Those are kept for three days. Each attempt uploads under its own
name (`github-pages-<attempt>`), because Pages refuses to choose between two artifacts
of one name. A re-run uses the workflow and sources of the original commit, so a site
that is too large needs a new run after the fix.
