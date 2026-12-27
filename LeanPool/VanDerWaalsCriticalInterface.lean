/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VanDerWaalsCriticalInterface.Attainment
public import LeanPool.VanDerWaalsCriticalInterface.Basic
public import LeanPool.VanDerWaalsCriticalInterface.Evolution
public import LeanPool.VanDerWaalsCriticalInterface.Falsification
public import LeanPool.VanDerWaalsCriticalInterface.Interval
public import LeanPool.VanDerWaalsCriticalInterface.Regimes

/-!
# Van der Waals critical-temperature crossing with shifted excluded volume

Source: url:https://github.com/malahydeal/lean-pool/tree/fe1418621960d2d51db5796ea819ef36dd2ef8e0
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.VanDerWaalsCriticalInterface.vdw_profile_exact`,
  `LeanPool.VanDerWaalsCriticalInterface.critical_temperature_regime_exact`,
  `LeanPool.VanDerWaalsCriticalInterface.critical_temperature_crossing`,
  `LeanPool.VanDerWaalsCriticalInterface.cross_readout_consistency`,
  `LeanPool.VanDerWaalsCriticalInterface.width_identification`,
  `LeanPool.VanDerWaalsCriticalInterface.monotonicity_exact`,
  `LeanPool.VanDerWaalsCriticalInterface.interval_readout_bounds`,
  `LeanPool.VanDerWaalsCriticalInterface.interval_width_bounds`,
  `LeanPool.VanDerWaalsCriticalInterface.interval_common_width`,
  `LeanPool.VanDerWaalsCriticalInterface.width_ramp_evolution`,
  `LeanPool.VanDerWaalsCriticalInterface.temperature_and_spinodal_evolution`,
  `LeanPool.VanDerWaalsCriticalInterface.accumulation_exact`,
  `LeanPool.VanDerWaalsCriticalInterface.tolerance_attainment`,
  `LeanPool.VanDerWaalsCriticalInterface.finite_arrival_obstruction`,
  `LeanPool.VanDerWaalsCriticalInterface.driven_attainment`,
  `LeanPool.VanDerWaalsCriticalInterface.width_regimes`,
  `LeanPool.VanDerWaalsCriticalInterface.scaling_regimes`,
  `LeanPool.VanDerWaalsCriticalInterface.degeneracy_obstruction`,
  `LeanPool.VanDerWaalsCriticalInterface.falsification_kill_criteria`,
  `LeanPool.VanDerWaalsCriticalInterface.capstone_van_der_waals_critical_interface`,
  `LeanPool.VanDerWaalsCriticalInterface.positive_isotherm_slope_iff`,
  `LeanPool.VanDerWaalsCriticalInterface.common_width_exists_iff`,
  `LeanPool.VanDerWaalsCriticalInterface.critical_pressure_attained_iff`
Tags: mathematical-physics, interface, falsification
MSC: 82C20, 35Q60
-/

/-! ## Model scope

The critical-temperature crossing and reduced isotherm slope are derived
from the rational van der Waals equation with a shifted excluded volume.
Equilibrium phase coexistence requires a separate calculation.

The original Lean development is by Joseph Bolle and Kai. Joseph Bolle's
background paper and Greg D. Partin's C19 foundation are credited in the
formalization metadata.
-/
