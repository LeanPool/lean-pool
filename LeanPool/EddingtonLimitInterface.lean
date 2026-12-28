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
  `LeanPool.EddingtonLimitInterface.margin_inj_width`,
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
  `LeanPool.EddingtonLimitInterface.physical_common_width_feasible_iff`,
  `LeanPool.EddingtonLimitInterface.critOpacity_eq_iff_width_ratio_eq`,
  `LeanPool.EddingtonLimitInterface.physical_scale_width_fit_iff`,
  `LeanPool.EddingtonLimitInterface.physical_width_with_scale_band_iff`
Tags: mathematical-physics, interface, falsification
MSC: 85A15, 76E15
-/

/-!
## Conventional limit and candidate model

In spherical accretion the balance of gravity and radiative acceleration gives
`4π G M c / κ`. Below it, gravity exceeds radiative acceleration in that balance.
[University of Wyoming lecture notes](https://physics.uwyo.edu/~chip/Classes/ASTR4610/Lec_Gravity.pdf#page=15)
[Eddington §82](https://archive.org/details/internalconstitu0000unse_n4w5/page/115/mode/1up)
derives a necessary upper bound on opacity under stellar equilibrium assumptions.

The rational model groups the constants into the declared coefficient `k`.
It stipulates the width factor `H / (H + sigma)` and the luminosity gain law.

The model margin is the stipulated luminosity limit minus actual luminosity.
The physical single-readout inverse specializes the Measured Cold Front attenuation
inverse by Joseph Bolle and Kai. The joint interval result extends the pinned Lean
formalization to a nonempty finite family of positive, ordered opacity bands at
known positive masses and common positive luminosity and coefficient. At unknown
scale the exact readout identifies the width-to-scale ratio. The jointly feasible
scale and width pairs lie between the rays given by the unit-scale width bounds.
If the bands have a common fit at unit scale, a positive closed scale interval
gives sharp attainable width bounds.
The luminosity iteration has a negative model margin at some step if the target
margin is negative and the gain is positive and at most one.
-/
