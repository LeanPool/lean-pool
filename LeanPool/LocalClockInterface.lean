/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LocalClockInterface.Attainment
public import LeanPool.LocalClockInterface.Basic
public import LeanPool.LocalClockInterface.Evolution
public import LeanPool.LocalClockInterface.Falsification
public import LeanPool.LocalClockInterface.Observations
public import LeanPool.LocalClockInterface.Regimes

/-!
# Local clock interface: calibrated redshift and admissible relaxation

Source: url:https://github.com/malahydeal/lean-pool/tree/8c672b8da6559d08bce4f93b119d99aff593b687/LeanPool/LocalClockInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.LocalClockInterface.rate_softening`,
  `LeanPool.LocalClockInterface.depth_ordering`, `LeanPool.LocalClockInterface.redshift_ratio`,
  `LeanPool.LocalClockInterface.three_clock_closure`,
  `LeanPool.LocalClockInterface.width_identification`,
  `LeanPool.LocalClockInterface.horizon_threshold`,
  `LeanPool.LocalClockInterface.evolution_closed_form`,
  `LeanPool.LocalClockInterface.phase_accumulation`,
  `LeanPool.LocalClockInterface.tolerance_attainment`,
  `LeanPool.LocalClockInterface.finite_arrival_obstruction`,
  `LeanPool.LocalClockInterface.driven_attainment`, `LeanPool.LocalClockInterface.gain_regimes`,
  `LeanPool.LocalClockInterface.width_scaling_regimes`,
  `LeanPool.LocalClockInterface.ratio_obstruction`,
  `LeanPool.LocalClockInterface.falsification_kill_criteria`,
  `LeanPool.LocalClockInterface.capstone_local_clock_interface`,
  `LeanPool.LocalClockInterface.widthFromRedshift_eq`,
  `LeanPool.LocalClockInterface.all_clock_samples_positive_iff`
Tags: mathematical-physics, interface, falsification
MSC: 83C10, 83D05
-/

/-!
The candidate rational model computes the squared local rate as one minus effective depth. Its
width reduces the effective depth by a factor determined by the known scale and width. At
distinct known depths and a common known positive scale, a measured squared redshift ratio
determines nonnegative width when the deeper squared rate is positive. The static deficit ratio
cancels width, and a single squared rate without calibration cannot identify width or depth. For
stable gain, all evolving squared rates stay positive exactly when the width clears the initial
depth threshold and the applicable target or first-step condition holds. The accumulated
quantity sums squared-rate samples. Positive samples give an increasing sum.
-/
