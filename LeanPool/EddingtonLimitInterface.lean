/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EddingtonLimitInterface.Attainment
public import LeanPool.EddingtonLimitInterface.Basic
public import LeanPool.EddingtonLimitInterface.Evolution
public import LeanPool.EddingtonLimitInterface.Falsification
public import LeanPool.EddingtonLimitInterface.Interval
public import LeanPool.EddingtonLimitInterface.PhysicalInterval
public import LeanPool.EddingtonLimitInterface.Regimes

/-!
# Eddington limit interface: width softening and physical opacity readouts

Source: url:https://github.com/malahydeal/lean-pool/tree/2457d248c85f31d4e6cb6c2b6d4e6065c3420772/LeanPool/EddingtonLimitInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.EddingtonLimitInterface.softening_exact`,
  `LeanPool.EddingtonLimitInterface.margin_ordering`,
  `LeanPool.EddingtonLimitInterface.blowout_threshold_exact`,
  `LeanPool.EddingtonLimitInterface.crit_ratio_exact`,
  `LeanPool.EddingtonLimitInterface.width_identification`,
  `LeanPool.EddingtonLimitInterface.crit_threshold`,
  `LeanPool.EddingtonLimitInterface.margin_accumulation_exact`,
  `LeanPool.EddingtonLimitInterface.interval_crit_bounds`,
  `LeanPool.EddingtonLimitInterface.interval_width_bounds`,
  `LeanPool.EddingtonLimitInterface.interval_common_width`,
  `LeanPool.EddingtonLimitInterface.evolution_closed_form`,
  `LeanPool.EddingtonLimitInterface.deviation_accumulation`,
  `LeanPool.EddingtonLimitInterface.tolerance_attainment`,
  `LeanPool.EddingtonLimitInterface.finite_arrival_obstruction`,
  `LeanPool.EddingtonLimitInterface.driven_attainment`,
  `LeanPool.EddingtonLimitInterface.gain_regimes`,
  `LeanPool.EddingtonLimitInterface.width_scaling_regimes`,
  `LeanPool.EddingtonLimitInterface.degeneracy_obstruction`,
  `LeanPool.EddingtonLimitInterface.falsification_kill_criteria`,
  `LeanPool.EddingtonLimitInterface.capstone_eddington_limit_interface`,
  `LeanPool.EddingtonLimitInterface.physical_width_inverse_iff`,
  `LeanPool.EddingtonLimitInterface.physical_interval_crit_iff`,
  `LeanPool.EddingtonLimitInterface.physical_interval_endpoints`,
  `LeanPool.EddingtonLimitInterface.physical_common_width_interval_iff`,
  `LeanPool.EddingtonLimitInterface.physical_common_width_feasible_iff`
Tags: mathematical-physics, interface, falsification
MSC: 85A15, 76E15
-/

/-!
## Conventional limit and candidate model

Balancing gravity and radiative acceleration gives the Eddington luminosity
`4π G M c / κ`. [University of Wyoming lecture notes](https://physics.uwyo.edu/~chip/Classes/ASTR4610/Lec_Gravity.pdf#page=15)

The rational model groups the constants into the declared coefficient `k`.
It stipulates the width factor `H / (H + sigma)` and the luminosity gain law.

The physical inverse and joint interval results extend the pinned Lean formalization
by Joe Bolle and Kai. The opacity bounds assume a common positive luminosity,
coefficient, and scale and use the positive mass of each readout. The luminosity
iteration has a negative margin at some step if the target margin is negative and
the gain is positive and at most one.
-/
