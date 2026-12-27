/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AcousticRulerInterface.Attainment
public import LeanPool.AcousticRulerInterface.Basic
public import LeanPool.AcousticRulerInterface.Calibration
public import LeanPool.AcousticRulerInterface.Evolution
public import LeanPool.AcousticRulerInterface.Falsification
public import LeanPool.AcousticRulerInterface.Interval
public import LeanPool.AcousticRulerInterface.Regimes

/-!
# Acoustic ruler interface: physical angle bands and timed calibration

Source: url:https://github.com/malahydeal/lean-pool/tree/8d9171872083eb8d387c30809d501688cc1f3f8d/LeanPool/AcousticRulerInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.AcousticRulerInterface.ruler_shift`,
  `LeanPool.AcousticRulerInterface.angle_ordering`,
  `LeanPool.AcousticRulerInterface.two_distance_ratio`,
  `LeanPool.AcousticRulerInterface.three_distance_closure`,
  `LeanPool.AcousticRulerInterface.width_identification`,
  `LeanPool.AcousticRulerInterface.distance_bias`,
  `LeanPool.AcousticRulerInterface.interval_bounds_sharp`,
  `LeanPool.AcousticRulerInterface.interval_two_distance_feasibility`,
  `LeanPool.AcousticRulerInterface.interval_third_distance_prediction`,
  `LeanPool.AcousticRulerInterface.evolution_closed_form`,
  `LeanPool.AcousticRulerInterface.angle_accumulation`,
  `LeanPool.AcousticRulerInterface.tolerance_attainment`,
  `LeanPool.AcousticRulerInterface.finite_arrival_obstruction`,
  `LeanPool.AcousticRulerInterface.driven_attainment`,
  `LeanPool.AcousticRulerInterface.gain_regimes`,
  `LeanPool.AcousticRulerInterface.width_scaling_regimes`,
  `LeanPool.AcousticRulerInterface.ratio_obstruction`,
  `LeanPool.AcousticRulerInterface.falsification_kill_criteria`,
  `LeanPool.AcousticRulerInterface.capstone_acoustic_ruler_interface`,
  `LeanPool.AcousticRulerInterface.physical_joint_width_iff`,
  `LeanPool.AcousticRulerInterface.physical_two_distance_feasible_iff`,
  `LeanPool.AcousticRulerInterface.physical_two_distance_endpoints`,
  `LeanPool.AcousticRulerInterface.physical_third_prediction_iff`,
  `LeanPool.AcousticRulerInterface.physical_third_prediction_tightening`,
  `LeanPool.AcousticRulerInterface.widthIter_physical_iff`,
  `LeanPool.AcousticRulerInterface.timed_ruler_width_recovery`,
  `LeanPool.AcousticRulerInterface.timed_ruler_width_feasible_iff`,
  `LeanPool.AcousticRulerInterface.timed_target_band_feasible_iff`
Tags: mathematical-physics, interface, falsification
MSC: 83F05, 85A40
-/

/-!
Angle bands at two distances give a clipped width interval and exact predictions
at a third distance. Readings at steps zero and one at known positive distances separate
the ruler and initial width when the target is known and gain is nonzero. With gain in
`(0, 2]`, the target-band criterion selects the least nonnegative target compatible with
both reconstructed widths and tests that the ruler is positive. Eisenstein et al. report
the observed acoustic peak as a standard ruler. The width law is a model input.
[Eisenstein et al. (2005)](https://doi.org/10.1086/466512)
-/
