/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# DefectBoundState

Original Lean formalization by Joe Bolle with Kai,
released under Apache-2.0 as in the file headers.
Candidate model only. Claims only what Lean proves.

One specified model, stated in full: a
nearest-neighbour harmonic chain on the half-line
of sites `n = 0, 1, 2, ...` with one defect site
at `n = 0`, changed on-site term `a + d` and
changed bond stiffness `s`, bulk on-site term `a`
and coupling `t > 0`. For the geometric ansatz
`u n = A * r ^ n` with `-1 < r < 1`, this project
proves the eigenvalue characterization through the
defect relation `(t - s) * r^2 + d * r + t = 0`;
for the pure on-site defect `s = t`, existence of a
bound mode iff the defect is strong, `d < -t` or
`t < d`, with forced decay factor `r = -t / d` and
energy `E = a + d + t^2 / d`, uniqueness, and sign
regimes (repulsive defect: alternating decay above
the band; attractive: monotone decay below it; weak
defect: nothing bound, thresholds exactly at the
band edges). No bound mode energy lies in the bulk
band `[a - 2t, a + 2t]`. The stiffness-only defect
binds only for `s > 2t`. Localization: normalization
sum `A^2 / (1 - r^2)` in closed form from geometric
sums proved by induction, energy outside radius
`N` exactly the fraction `(r^2) ^ N` with Bernoulli
suppression bounds, mean-position localization
length at most `r^2 / (1 - r^2)` from the moment
sum, defect-site weight `1 - r^2`, inverse
participation ratio `(1 - r^2) / (1 + r^2)`,
falsification kill criteria, and anti-fitting:
every decay rate is fitted by some defect strength
`d = -t / r`, so the defect must be fixed
independently for existence to count as evidence.

Overlap fence. SigmaGeometry proves sector-geometry
statements about a declared healing-length candidate
`xi^2 = 6 / 19` and a carbon spacing link;
SectorReadout proves readout inversion and
heavy-sector coordinate transport for declared
density channels. This project contains no `xi`, no
sigma candidate, no healing-length identification,
no sector readout, and no density channel, and
re-proves none of their mains. Its localization
length is the mean position of a specified chain
mode, not sigma; its subject is the spectral theory
of one defect in one specified chain.

Background: Joseph Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 Lean source. The chain and its
parameters `a`, `d`, `s`, `t` are declared model
inputs, not derived from the superfluid bubble
model, a continuum limit, or measured data, and no
physical identification of the mode is claimed. The
C19 lattice foundation is Greg D. Partin's
construction (c19-core), credited distinctly;
Partin is not a coauthor, and no derivation from
C19 dynamics is claimed. Finite-chain effects,
disorder, longer-range coupling, and complex
amplitudes are outside the specified model.

Entry point: `LeanPool.DefectBoundState.Imports`.
-/
