/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.CapillaryRiseInterface.Attainment
public import LeanPool.CapillaryRiseInterface.Basic
public import LeanPool.CapillaryRiseInterface.Evolution
public import LeanPool.CapillaryRiseInterface.Falsification
public import LeanPool.CapillaryRiseInterface.Interval
public import LeanPool.CapillaryRiseInterface.Regimes

/-!
# Capillary column dynamics under a widening pore

Source: url:https://github.com/malahydeal/lean-pool/tree/267daafedb15b483ccee5f63e851a0cf9281648d/LeanPool/CapillaryRiseInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.CapillaryRiseInterface.capillary_profile_exact`,
  `LeanPool.CapillaryRiseInterface.derived_height_law`,
  `LeanPool.CapillaryRiseInterface.threshold_regime_exact`,
  `LeanPool.CapillaryRiseInterface.width_flips_rise`,
  `LeanPool.CapillaryRiseInterface.cross_readout_consistency`,
  `LeanPool.CapillaryRiseInterface.width_identification`,
  `LeanPool.CapillaryRiseInterface.interval_readout_bounds`,
  `LeanPool.CapillaryRiseInterface.interval_unbounded_width`,
  `LeanPool.CapillaryRiseInterface.interval_width_bounds`,
  `LeanPool.CapillaryRiseInterface.interval_common_width`,
  `LeanPool.CapillaryRiseInterface.column_evolution`,
  `LeanPool.CapillaryRiseInterface.direction_evolution`,
  `LeanPool.CapillaryRiseInterface.widening_column_eventual_retreat`,
  `LeanPool.CapillaryRiseInterface.accumulation_exact`,
  `LeanPool.CapillaryRiseInterface.tolerance_attainment`,
  `LeanPool.CapillaryRiseInterface.finite_arrival_obstruction`,
  `LeanPool.CapillaryRiseInterface.driven_attainment`,
  `LeanPool.CapillaryRiseInterface.admissible_regimes`,
  `LeanPool.CapillaryRiseInterface.scaling_regimes`,
  `LeanPool.CapillaryRiseInterface.degeneracy_obstruction`,
  `LeanPool.CapillaryRiseInterface.falsification_kill_criteria`,
  `LeanPool.CapillaryRiseInterface.capstone_capillary_rise`
Tags: mathematical-physics, interface, falsification
MSC: 76B45, 35Q35
-/

/-! ## Mathematical overview

Jurin's capillary balance gives the equilibrium height when the drive
is known. The width-fed recurrence applies it at each sampled width,
giving an eventual strict retreat under a widening ramp. The frozen
iteration is a specialization of PreparedStability and includes an exact
two-cycle at gain two. The readout inverse distinguishes bounded,
unbounded and empty compatible width sets.

The manifest links the original Apache-2.0 Lean source, the lecture notes
for Jurin's law, and the reused PreparedStability result.
-/
