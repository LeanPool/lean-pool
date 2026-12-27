/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalAngleInterface.Attainment
public import LeanPool.CriticalAngleInterface.Basic
public import LeanPool.CriticalAngleInterface.Evolution
public import LeanPool.CriticalAngleInterface.Falsification
public import LeanPool.CriticalAngleInterface.Interval
public import LeanPool.CriticalAngleInterface.Regimes

/-!
# Critical angle interface: width moves the feasibility threshold

Source: url:https://github.com/malahydeal/lean-pool/tree/3c058f0f9e5c3602045ca53e6597c82f2ec34632/LeanPool/CriticalAngleInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.CriticalAngleInterface.softening_exact`,
  `LeanPool.CriticalAngleInterface.feasibility_threshold`,
  `LeanPool.CriticalAngleInterface.critical_sine_ordering`,
  `LeanPool.CriticalAngleInterface.elimination_threshold`,
  `LeanPool.CriticalAngleInterface.ratio_closure_exact`,
  `LeanPool.CriticalAngleInterface.width_identification`,
  `LeanPool.CriticalAngleInterface.readout_threshold`,
  `LeanPool.CriticalAngleInterface.interval_readout_bounds`,
  `LeanPool.CriticalAngleInterface.interval_width_bounds`,
  `LeanPool.CriticalAngleInterface.interval_common_width`,
  `LeanPool.CriticalAngleInterface.interval_common_physical_width`,
  `LeanPool.CriticalAngleInterface.evolution_closed_form`,
  `LeanPool.CriticalAngleInterface.ramp_bounded_crossing_iff_first`,
  `LeanPool.CriticalAngleInterface.accumulation_exact`,
  `LeanPool.CriticalAngleInterface.tolerance_attainment`,
  `LeanPool.CriticalAngleInterface.finite_arrival_obstruction`,
  `LeanPool.CriticalAngleInterface.driven_attainment`,
  `LeanPool.CriticalAngleInterface.ratio_regimes`,
  `LeanPool.CriticalAngleInterface.scaling_regimes`,
  `LeanPool.CriticalAngleInterface.degeneracy_obstruction`,
  `LeanPool.CriticalAngleInterface.falsification_kill_criteria`,
  `LeanPool.CriticalAngleInterface.capstone_critical_angle_interface`,
  `LeanPool.CriticalAngleInterface.marginRamp_margin`,
  `LeanPool.CriticalAngleInterface.marginRamp_feasible_and_attains_tolerance`
Tags: mathematical-physics, interface, falsification
MSC: 78A05, 78A10
-/

/-!
The [original Lean baseline](https://github.com/malahydeal/lean-pool/tree/3c058f0f9e5c3602045ca53e6597c82f2ec34632/LeanPool/CriticalAngleInterface)
records Joseph Bolle's research direction and Kai's original Lean proof work. The
[Lean Pool follow-up](https://github.com/malahydeal/lean-pool/commit/e8736fa983fd4fd63180bb3341855e8d9535ed58)
adds the two-band feasibility test and the exact bounded first-crossing criterion.

The rational model softens the sharp Snell readout. Single-band width bounds reuse the
pooled coherent-bounce interval image, and the width inverse rescales the pooled load
inverse. Two physical readout bands with positive lower endpoints share a width exactly
when the bands capped at the sharp sine and one stay nonempty and their inverse intervals
overlap. For a positive increment the ramp has a strict crossing at or below one exactly
when its first strict crossing is at or below one. With fixed ratio, scale and positive
incident sine, every target strictly between zero and the sharp sine yields a unique
positive width. A separate ramp driven by the current margin has an exact
geometric margin and stays below a physical critical sine at positive subunit effective gain.
-/
