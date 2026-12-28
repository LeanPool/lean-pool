/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiffusionWidthInterface.Attainment
public import LeanPool.DiffusionWidthInterface.Basic
public import LeanPool.DiffusionWidthInterface.Evolution
public import LeanPool.DiffusionWidthInterface.Falsification
public import LeanPool.DiffusionWidthInterface.Interval
public import LeanPool.DiffusionWidthInterface.Regimes

/-!
# Diffusion width interface: exact recovery from observation bands

Source: url:https://github.com/malahydeal/lean-pool/tree/28c83e4d4d8b9291884e95dc4c6f38e33cbff01c/LeanPool/DiffusionWidthInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.DiffusionWidthInterface.bounded_coefficient_width_iff`,
  `LeanPool.DiffusionWidthInterface.bounded_coefficient_recovery_iff`,
  `LeanPool.DiffusionWidthInterface.intercept_exact`,
  `LeanPool.DiffusionWidthInterface.readout_ordering`,
  `LeanPool.DiffusionWidthInterface.target_time_exact`,
  `LeanPool.DiffusionWidthInterface.ratio_closure_exact`,
  `LeanPool.DiffusionWidthInterface.width_identification`,
  `LeanPool.DiffusionWidthInterface.readout_threshold`,
  `LeanPool.DiffusionWidthInterface.accumulation_exact`,
  `LeanPool.DiffusionWidthInterface.interval_readout_bounds`,
  `LeanPool.DiffusionWidthInterface.interval_width_bounds`,
  `LeanPool.DiffusionWidthInterface.interval_common_width`,
  `LeanPool.DiffusionWidthInterface.interval_readout_feasible_iff`,
  `LeanPool.DiffusionWidthInterface.joint_interval_feasibility`,
  `LeanPool.DiffusionWidthInterface.evolution_closed_form`,
  `LeanPool.DiffusionWidthInterface.deviation_accumulation`,
  `LeanPool.DiffusionWidthInterface.tolerance_attainment`,
  `LeanPool.DiffusionWidthInterface.finite_arrival_obstruction`,
  `LeanPool.DiffusionWidthInterface.driven_attainment`,
  `LeanPool.DiffusionWidthInterface.step_regimes`,
  `LeanPool.DiffusionWidthInterface.width_scaling_regimes`,
  `LeanPool.DiffusionWidthInterface.degeneracy_obstruction`,
  `LeanPool.DiffusionWidthInterface.falsification_kill_criteria`,
  `LeanPool.DiffusionWidthInterface.localization_observation_equivalence`,
  `LeanPool.DiffusionWidthInterface.capstone_diffusion_width_interface`
Tags: mathematical-physics, interface, falsification
MSC: 60J60, 82C31
-/

/-! ## Observational scope

For two ordered positive lags, observation bands and an independent coefficient interval
give exact lower and upper bounds on the compatible squared width. For each width in
the projected interval, the proof reconstructs a compatible coefficient. A nonnegative
rational width and compatible coefficient exist when the interval has positive span or
is a singleton at a rational square. At exact readouts, two ordered lags identify the
affine slope and intercept using ScaleBridge.

The localization comparison identifies affine extensions of Michalet's zero-exposure
formula, whose zero-time intercept is extrapolated from positive observation lags.
-/
