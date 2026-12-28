/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BlackbodyInterface.Attainment
public import LeanPool.BlackbodyInterface.Basic
public import LeanPool.BlackbodyInterface.Evolution
public import LeanPool.BlackbodyInterface.Falsification
public import LeanPool.BlackbodyInterface.Interval
public import LeanPool.BlackbodyInterface.JointReadout
public import LeanPool.BlackbodyInterface.Regimes

/-!
# Blackbody interface: joint flux and peak feasibility

Source: url:https://github.com/malahydeal/lean-pool/tree/effcaf8a2f26e06e508bf38d6f42c1a742892570/LeanPool/BlackbodyInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.BlackbodyInterface.softening_exact`,
  `LeanPool.BlackbodyInterface.flux_exact`, `LeanPool.BlackbodyInterface.peak_exact`,
  `LeanPool.BlackbodyInterface.cross_readout_invariant`,
  `LeanPool.BlackbodyInterface.readout_ordering`,
  `LeanPool.BlackbodyInterface.width_identification`,
  `LeanPool.BlackbodyInterface.readout_threshold`,
  `LeanPool.BlackbodyInterface.interval_readout_bounds`,
  `LeanPool.BlackbodyInterface.interval_width_bounds`,
  `LeanPool.BlackbodyInterface.interval_common_width`,
  `LeanPool.BlackbodyInterface.evolution_closed_form`,
  `LeanPool.BlackbodyInterface.deviation_accumulation`,
  `LeanPool.BlackbodyInterface.tolerance_attainment`,
  `LeanPool.BlackbodyInterface.finite_arrival_obstruction`,
  `LeanPool.BlackbodyInterface.driven_attainment`, `LeanPool.BlackbodyInterface.temp_regimes`,
  `LeanPool.BlackbodyInterface.width_scaling_regimes`,
  `LeanPool.BlackbodyInterface.degeneracy_obstruction`,
  `LeanPool.BlackbodyInterface.falsification_kill_criteria`,
  `LeanPool.BlackbodyInterface.capstone_blackbody_interface`,
  `LeanPool.BlackbodyInterface.calibrated_joint_readout_iff`,
  `LeanPool.BlackbodyInterface.calibrated_joint_windows_iff`,
  `LeanPool.BlackbodyInterface.calibrated_quartic_flux_windows_iff`,
  `LeanPool.BlackbodyInterface.calibrated_common_width_feasible_iff`,
  `LeanPool.BlackbodyInterface.calibrated_ramp_parameters`,
  `LeanPool.BlackbodyInterface.calibrated_ramp_feasible_iff`,
  `LeanPool.BlackbodyInterface.calibrated_ramp_effective_window`
Tags: mathematical-physics, interface, falsification
MSC: 82D10, 85A25
-/

/-!
## Conventional laws and candidate model

Wien's displacement law gives inverse-temperature peak wavelength. Stefan's
law gives emitted power proportional to surface area times the fourth power
of temperature. [OpenStax, University Physics Volume 3, §6.1](https://openstax.org/books/university-physics-volume-3/pages/6-1-blackbody-radiation)

The candidate model applies the laws at effective temperature `T * H / (H + sigma)`.
The flux–peak invariant checks agreement on one effective temperature and holds
also at zero width. The original witnesses give the same flux and peak pair
despite different sharp temperatures and widths. Joint feasibility and ramp
calibration extend the pinned original Lean formalization.
-/
