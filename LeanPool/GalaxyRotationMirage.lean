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
Authors: Joseph Bolle, Kai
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
## Model scope

For positive gains with sum below two, the two-shell trajectory has nonnegative excess at
every step exactly when both initial and first-step excesses are nonnegative and the limiting
squared speed reaches both baryonic baselines. For gain sum at most one, the plateau condition
suffices from a nonnegative start. A plateau below either baseline forces a negative excess at
a finite step. The closed forms divide by the gain sum, and the positive equal-gain case
specializes PreparedStability. The flat squared-speed level in Lean is a model target. Rubin,
Ford and Thonnard found that most Sc rotation curves were still rising at the last measured
radius. In their sample, flat curves occurred only in the largest galaxies.

Joe Bolle and Kai authored the original Lean baseline. Vasily Ilin and Codex contributed the
Lean Pool admissibility extension. The observational source is Rubin, Ford and Thonnard, ApJ
238, 471–487, Sections IV and VIII.
-/
