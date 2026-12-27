/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.BuoyancyDraftInterface.Attainment
public import LeanPool.BuoyancyDraftInterface.Basic
public import LeanPool.BuoyancyDraftInterface.Evolution
public import LeanPool.BuoyancyDraftInterface.Falsification
public import LeanPool.BuoyancyDraftInterface.Interval
public import LeanPool.BuoyancyDraftInterface.Regimes

/-!
# Buoyancy draft for layered and linearly widening specimens

Source: url:https://github.com/malahydeal/lean-pool/tree/ba8c222dfc8c38cd323565927279d381cbc0761c
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.BuoyancyDraftInterface.buoyancy_profile_exact`,
  `LeanPool.BuoyancyDraftInterface.derived_draft_law`,
  `LeanPool.BuoyancyDraftInterface.threshold_regime_exact`,
  `LeanPool.BuoyancyDraftInterface.width_flips_float`,
  `LeanPool.BuoyancyDraftInterface.cross_readout_consistency`,
  `LeanPool.BuoyancyDraftInterface.width_identification`,
  `LeanPool.BuoyancyDraftInterface.interval_readout_bounds`,
  `LeanPool.BuoyancyDraftInterface.interval_width_bounds`,
  `LeanPool.BuoyancyDraftInterface.interval_common_width`,
  `LeanPool.BuoyancyDraftInterface.draft_evolution`,
  `LeanPool.BuoyancyDraftInterface.direction_evolution`,
  `LeanPool.BuoyancyDraftInterface.accumulation_exact`,
  `LeanPool.BuoyancyDraftInterface.tolerance_attainment`,
  `LeanPool.BuoyancyDraftInterface.finite_arrival_obstruction`,
  `LeanPool.BuoyancyDraftInterface.driven_attainment`,
  `LeanPool.BuoyancyDraftInterface.admissible_regimes`,
  `LeanPool.BuoyancyDraftInterface.scaling_regimes`,
  `LeanPool.BuoyancyDraftInterface.degeneracy_obstruction`,
  `LeanPool.BuoyancyDraftInterface.falsification_kill_criteria`,
  `LeanPool.BuoyancyDraftInterface.capstone_buoyancy_draft`,
  `LeanPool.BuoyancyDraftInterface.physical_draft_target_iff`,
  `LeanPool.BuoyancyDraftInterface.tapered_equilibrium_iff`
Tags: mathematical-physics, interface, falsification
MSC: 76B45, 35Q35
-/

/-! ## Model scope

The equilibrium condition specializes Archimedes’ principle to a layered
constant-section specimen and a linearly widening specimen. A calculated
draft above the specimen height exceeds the available displacement.
The discrete fixed-width dynamics use the shared affine iteration.
-/
