/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# TwoCarrierMixing

Original Lean formalization by Joe Bolle with Kai,
released under Apache-2.0 as in the file headers.
Candidate model only. Claims only what Lean proves.

A specified two-carrier model: bare levels `m + d` and
`m - d` (centre `m`, signed half-detuning `d`) coupled
by signed coupling `g`, the symmetric system with rows
`(m + d, g)` and `(g, m - d)` over the rationals.
Eigenvalues `m + s` and `m - s` through the
discriminant `d * d + g * g` for a declared root `s`;
avoided-crossing squared gap `4 * (d * d + g * g)` at
least `(2 * absRat g) ^ 2` with equality exactly at
resonance `d = 0`; no crossing at nonzero coupling;
orthogonal eigenvector mixing ratios with carrier
weights maximal at resonance; squared energy-transfer
amplitude `g * g / (d * d + g * g)` in `[0, 1]`, one
exactly at resonance, at least half exactly inside the
resonance width `absRat d ≤ absRat g`; exact decoupling
enclosures; gap-alone non-identifiability proved by
the detuning-coupling swap, joint gap-and-amplitude
identifiability of both squares; explicit falsification
thresholds. Squared quantities throughout: no square
root, no floating point, no Mathlib.

Overlap fence. SectorReadout proves readout theory for
sector quantities and DensityGradient proves
density-gradient gate theory. This project contains no
readout and no gradient, and re-proves none of their
mains; its subject is the mixing gap and transfer
amplitude of two coupled carriers, a different object
with different kill criteria.

Background record: Joseph Bolle, superfluid-bubble
main paper, Zenodo DOI 10.5281/zenodo.24525538, CC BY
4.0, distinct from this Apache-2.0 Lean source. The
two-carrier system is a specified model in that
setting; that any physical carrier pair is this system,
and what forces `m`, `d`, and `g`, remain open and are
not claimed. The C19 lattice foundation is Greg D. Partin's
construction (c19-core), credited distinctly;
Partin is not a coauthor, and no derivation from C19
dynamics is claimed.

Entry point: `LeanPool.TwoCarrierMixing.Imports`.
-/
