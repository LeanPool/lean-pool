/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GalaxyRotationMirage.Admissibility
public import LeanPool.GalaxyRotationMirage.Attainment
public import LeanPool.GalaxyRotationMirage.Basic
public import LeanPool.GalaxyRotationMirage.Evolution
public import LeanPool.GalaxyRotationMirage.Falsification
public import LeanPool.GalaxyRotationMirage.Regimes

/-!
# Galaxy rotation mirage: two-shell relaxation and nonnegative excess

Source: url:https://github.com/malahydeal/lean-pool/tree/0063a33445eac8635179539699c4eb82c61f2c1a/LeanPool/GalaxyRotationMirage
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.GalaxyRotationMirage.baryonic_falloff_flatness_condition`,
  `LeanPool.GalaxyRotationMirage.apparent_mass_mirage_growth`,
  `LeanPool.GalaxyRotationMirage.flat_profile_attainment_family`,
  `LeanPool.GalaxyRotationMirage.sector_positivity_threshold`,
  `LeanPool.GalaxyRotationMirage.coupled_step_gap_budget_level`,
  `LeanPool.GalaxyRotationMirage.symmetric_budget_level_invariant`,
  `LeanPool.GalaxyRotationMirage.closed_form_evolution`,
  `LeanPool.GalaxyRotationMirage.flatness_attainment_tolerance`,
  `LeanPool.GalaxyRotationMirage.finite_arrival_obstruction`,
  `LeanPool.GalaxyRotationMirage.driven_level_attainment`,
  `LeanPool.GalaxyRotationMirage.gain_regimes`,
  `LeanPool.GalaxyRotationMirage.lensing_discrimination`,
  `LeanPool.GalaxyRotationMirage.real_mass_obstruction`,
  `LeanPool.GalaxyRotationMirage.falsification_kill_criteria`,
  `LeanPool.GalaxyRotationMirage.capstone_galaxy_rotation_mirage`,
  `LeanPool.GalaxyRotationMirage.negative_excess_of_limit_below`,
  `LeanPool.GalaxyRotationMirage.stable_nonnegative_excess_iff`,
  `LeanPool.GalaxyRotationMirage.nonoscillatory_nonnegative_excess_iff`
Tags: mathematical-physics, galaxy-rotation, interface, falsification
MSC: 85A05, 85A15
-/

/-!
## Model and observational context

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known circular
orbit relation and the specified dynamics.

Known relation: squared circular speed is enclosed
gravitational parameter over radius, so the baryonic
term falls outward; measured rotation curves staying
roughly flat instead is the qualitative record
(Rubin, Ford and Thonnard 1980, cited for that
record only, no measured value used). Candidate: a
density sector excess growing outward by the exact
baryonic falloff holds the curve flat. The readout defines apparent
enclosed mass as radius times the flat squared speed, so at a positive
flat level the mass ratio equals the radius ratio.

The positive-gain stable update approaches flatness with signed
rational corrections. A nonnegative trajectory also requires the
plateau to reach both baryonic baselines and the initial and first
samples to lie in the nonnegative domain. At gain sum at most one,
only the initial sample and plateau need checking.

The lensing model compares two declared readouts. For positive
radius and excess, nonnegative baseline, and coupling in
`[0, 1]`, they agree exactly at unit coupling.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
