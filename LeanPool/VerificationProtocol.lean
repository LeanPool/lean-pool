/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# VerificationProtocol

Original Lean formalization by Joe Bolle with Kai, released
under Apache-2.0 as in the file headers. Candidate model
only. Claims only what Lean proves.

Verification theory for declared theory gates, formalizing
the status discipline of Joseph Bolle, "Verification of the
Superfluid Bubble Universe Framework: Lattice Reproduction,
Density Sectors, and Cosmological Checks",
https://doi.org/10.5281/zenodo.24611128. That Zenodo record
is CC BY and is background and declared-input source only,
distinct from this Apache-2.0 Lean source. Its rule: PASS
means checked, OPEN means not proven yet, FIT means numbers
were chosen to hit a target, FAIL means tested and did not
hold.

What is proved, over exact rationals with no statistical
model smuggled in: the z-score is the exact critical
pass/fail threshold; raising a decision threshold trades
counts above against counts at or below on any finite score
list; a product observation identifies neither factor, any
target is reachable by fitting either factor, and the level
set is exactly one rescaling orbit; two affine observations
identify slope and intercept exactly when their inputs
differ; affine interval images are exact; product error
propagation includes the cross term, with a counterexample
to dropping it; exact agreement between reproductions is
consistent with both being wrong by an arbitrary amount;
finite Markov and Chebyshev counting bounds ration far
entries against a squared-deviation budget; the union bound
and Bonferroni correction control many simultaneous gates,
with a necessity statement; look-elsewhere inflation over
`m` looks is exactly `m` times nominal in the disjoint
configuration; alpha spending is sound when budgets sum to
the level; Bayes-odds threshold crossing is an exact
likelihood-ratio quotient; gate ledgers compose soundly,
with one open, fit, or failed entry blocking the whole and
status counts exhausting the ledger.

Applied to the declared ledger: six passed checks, seven
open gates, one fit and four failures, whole-ledger pass
blocked, and exact declared-number arithmetic, including
the dispersion relative discrepancy `8 / 520693`, which
sits above the paper's rounded 0.0015 percent figure. The
C19 lattice foundation behind one declared check is Greg D.
Partin's construction, credited distinctly; Partin is not a
coauthor of this project and no C19 result is derived here.

No open gate is closed, no framework quantity is derived,
and no measured tie is claimed. Modules: `Basic`
(discrepancy, thresholds, decisive boxes, threshold
counts), `Identifiability` (anti-fitting, rescaling orbit,
two-observation identification), `ErrorPropagation`
(interval images, product and quotient error,
reproducibility fence, finite tail bounds),
`MultipleTesting` (union bound, Bonferroni, look-elsewhere,
alpha spending, replication, Bayes odds), `Gates` (ledger
composition, locked versus post-hoc thresholds, holdout
fence, declared audit).
-/
