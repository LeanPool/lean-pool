/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GriffithFlawInterface.Attainment
public import LeanPool.GriffithFlawInterface.Basic
public import LeanPool.GriffithFlawInterface.Evolution
public import LeanPool.GriffithFlawInterface.Falsification
public import LeanPool.GriffithFlawInterface.Interval
public import LeanPool.GriffithFlawInterface.Regimes

/-!
# Griffith flaw interface: energy slope, admissible histories and interval readouts

Source: url:https://github.com/malahydeal/lean-pool/tree/7799e7d0ac7b5f2953d76ff168738583de280e30/LeanPool/GriffithFlawInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.GriffithFlawInterface.flaw_profile_exact`,
  `LeanPool.GriffithFlawInterface.derived_energy_law`,
  `LeanPool.GriffithFlawInterface.threshold_regime_exact`,
  `LeanPool.GriffithFlawInterface.width_flips_growth`,
  `LeanPool.GriffithFlawInterface.cross_readout_consistency`,
  `LeanPool.GriffithFlawInterface.width_identification`,
  `LeanPool.GriffithFlawInterface.interval_readout_bounds`,
  `LeanPool.GriffithFlawInterface.interval_width_bounds`,
  `LeanPool.GriffithFlawInterface.interval_common_width`,
  `LeanPool.GriffithFlawInterface.width_ramp_evolution`,
  `LeanPool.GriffithFlawInterface.crack_orbit_evolution`,
  `LeanPool.GriffithFlawInterface.accumulation_exact`,
  `LeanPool.GriffithFlawInterface.tolerance_attainment`,
  `LeanPool.GriffithFlawInterface.finite_arrival_obstruction`,
  `LeanPool.GriffithFlawInterface.driven_attainment`,
  `LeanPool.GriffithFlawInterface.admissible_regimes`,
  `LeanPool.GriffithFlawInterface.scaling_regimes`,
  `LeanPool.GriffithFlawInterface.degeneracy_obstruction`,
  `LeanPool.GriffithFlawInterface.falsification_kill_criteria`,
  `LeanPool.GriffithFlawInterface.capstone_griffith_flaw`,
  `LeanPool.GriffithFlawInterface.energy_increase_iff`,
  `LeanPool.GriffithFlawInterface.admissible_crack_history`,
  `LeanPool.GriffithFlawInterface.interval_specimen_width_iff`,
  `LeanPool.GriffithFlawInterface.specimen_stress_target_iff`,
  `LeanPool.GriffithFlawInterface.supercritical_specimen_exit`,
  `LeanPool.GriffithFlawInterface.subcritical_specimen_exit`
Tags: mathematical-physics, interface, falsification
MSC: 74R10, 74A45
-/

/-!
For positive stress, modulus, and surface energy, the normalized rational quadratic balances surface
cost against elastic release, motivated by A. A. Griffith. It has a unique maximum over rational
widths at its critical width, where the slope changes sign. The finite-width increment has its own
exact sign criterion. The stipulated crack orbit with gain λ is the first coordinate of pair
relaxation with parameter −λ, initialized with the starting width and its reflection across the
critical width. For positive crack gain λ and an initial width in (0, H], the history through step
n stays in the specimen exactly when its closed-form endpoint lies in (0, H]. The extended orbit
eventually stays above H from a supercritical start and at nonpositive width from a subcritical
start. The inverse interval for the critical-stress-squared readout clips at H and can be empty.
Its lower endpoint is attained when a positive in-specimen width realizes the band. With positive
modulus, surface energy, and specimen size, a positive critical-stress-squared target is attainable
in the specimen exactly when it is at least the boundary readout.

[Griffith energy balance](https://doi.org/10.1098/rsta.1921.0006)
-/
