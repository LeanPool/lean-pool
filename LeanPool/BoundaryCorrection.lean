/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# BoundaryCorrection

Original Lean formalization by Joe Bolle with Kai,
released under Apache-2.0 as in the file headers.
Candidate model only. Claims only what Lean proves.

One narrow test: whether a density readout
`S_c = 2 * Q1 / sum4` on the C19 lattice reaches the
balance value `190` without fitting a parameter to
the target, and what a boundary correction applied
to breakup bonds only does to that readout. The
correction is modelled exactly as
`corrected s0 w c = s0 - c * w` with signed miss
`s - 190`. This project characterizes the correction
term: sign and magnitude bounds, exactly when it
vanishes, the unique crossing coefficient, fractional
regimes with dominance past twice crossing,
breakup-only versus global rescaling, the exact
arithmetic of the five reported route values
(gravity, twist, boundary, angle, combined), their
ordering and closeness, near-additivity of the two
single corrections, an exact tolerance interval, and
anti-fitting: balance by coefficient choice is always
possible, hence no evidence.

Overlap fence. BounceInterface (PR 1586) proves the
sharp-interface reflection law, stacks, lattice flux,
cold-front boxes, and boundary scatter attenuation.
ColdFrontMeasured (PR 1597) proves measurement theory
for that law. This project contains no reflection
coefficient, impedance ratio, cold front, or
attenuation load, and re-proves none of their mains;
its subject is the correction term in a density
balance test, a different readout with a different
target and different kill criteria.

Background records: Joseph Bolle, "Boundary
Correction Test for the Superfluid Bubble Density
Balance", Zenodo DOI 10.5281/zenodo.24760586, and the
main paper, Zenodo DOI 10.5281/zenodo.24525538, both
CC BY 4.0, distinct from this Apache-2.0 Lean source.
Reported route values enter as declared reported
decimals, not recomputed lattice sums. The C19
lattice foundation is Greg D. Partin's construction
(c19-core), credited distinctly; Partin is not a
coauthor, and no derivation from C19 dynamics is
claimed. The action variation forcing coefficient
`3 / 361` before the readout is computed remains
open, as do `rho_crit`, the SI scale bridge, `xi`,
and `sigma`.

Entry point: `LeanPool.BoundaryCorrection.Imports`.
-/
