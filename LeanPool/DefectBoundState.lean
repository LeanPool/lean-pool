/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DefectBoundState.Basic
public import LeanPool.DefectBoundState.Eigen
public import LeanPool.DefectBoundState.Existence
public import LeanPool.DefectBoundState.Falsification
public import LeanPool.DefectBoundState.Localization

/-!
# Defect bound state in a specified harmonic chain: existence condition on defect strength, sign regimes, band exclusion, and exponential localization

Source: url:https://github.com/malahydeal/lean-pool/tree/0a6a14c67ffc7f0220c9be2adf6ccb5b71b9fb3f/LeanPool/DefectBoundState
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.DefectBoundState.geometric_sum_closed`,
  `LeanPool.DefectBoundState.bulk_ansatz_iff`, `LeanPool.DefectBoundState.defect_ansatz_iff`,
  `LeanPool.DefectBoundState.bound_mode_characterization`,
  `LeanPool.DefectBoundState.no_bound_in_band`, `LeanPool.DefectBoundState.pure_onsite_explicit`,
  `LeanPool.DefectBoundState.pure_onsite_existence_iff`, `LeanPool.DefectBoundState.sign_regimes`,
  `LeanPool.DefectBoundState.no_bound_weak_defect`,
  `LeanPool.DefectBoundState.pure_onsite_uniqueness`,
  `LeanPool.DefectBoundState.stiffness_only_characterization`,
  `LeanPool.DefectBoundState.normalization_total`,
  `LeanPool.DefectBoundState.energy_tail_suppression`,
  `LeanPool.DefectBoundState.localization_mean_bound`,
  `LeanPool.DefectBoundState.defect_weight_ipr`,
  `LeanPool.DefectBoundState.falsification_kill_criteria`,
  `LeanPool.DefectBoundState.capstone_defect_bound_state`
Tags: mathematical-physics, lattice, spectral-theory, localization, falsification
MSC: 81Q10, 82B20
-/

/-!
# DefectBoundState

Original Lean formalization by Joe Bolle with Kai,
released under Apache-2.0 as in the file headers.
Candidate model only. Claims only what Lean proves.

One specified model, stated in full: a
nearest-neighbour harmonic chain on the half-line
of sites `n = 0, 1, 2, ...` with one defect site
at `n = 0`. The boundary row has on-site term `a + d` and
coefficient `s` for site 1. The row at site 1 uses the
bulk coefficient `t > 0` towards site 0, so the two rows
are asymmetric when `s ≠ t`. For the rational geometric
ansatz `u n = A * r ^ n` with `-1 < r < 1`, this project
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
band `[a - 2t, a + 2t]`. With `d = 0`, a geometric bound
mode requires `s > 2t` and a rational decay factor with
`r^2 = t / (s - t)`. Localization: normalization
sum `A^2 / (1 - r^2)` in closed form from geometric
sums proved by induction, energy outside radius
`N` exactly the fraction `(r^2) ^ N` with Bernoulli
suppression bounds, mean-position localization
length at most `r^2 / (1 - r^2)` from the moment
sum, defect-site weight `1 - r^2`, inverse
participation ratio `(1 - r^2) / (1 + r^2)`,
falsification kill criteria, and anti-fitting:
every nonzero rational decay rate in `(-1, 1)` is fitted by some defect strength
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
C19 context comes from Greg D. Partin's MIT-licensed C19Core and its Lean Pool port;
Partin is not a coauthor, and no derivation from
C19 dynamics is claimed. Finite-chain effects,
disorder, longer-range coupling, and complex
amplitudes are outside the specified model.

Entry point `LeanPool.DefectBoundState`.
-/
