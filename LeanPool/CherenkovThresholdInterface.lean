/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CherenkovThresholdInterface.Attainment
public import LeanPool.CherenkovThresholdInterface.Basic
public import LeanPool.CherenkovThresholdInterface.Evolution
public import LeanPool.CherenkovThresholdInterface.Falsification
public import LeanPool.CherenkovThresholdInterface.Interval
public import LeanPool.CherenkovThresholdInterface.LayerBalance
public import LeanPool.CherenkovThresholdInterface.Regimes

/-!
# Cherenkov threshold interface: width-softened index excess

Source: url:https://github.com/malahydeal/lean-pool/tree/ca4675b6989bc7153ccaf55e56466a9c1d3ef2af/LeanPool/CherenkovThresholdInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.CherenkovThresholdInterface.profile_exact`,
  `LeanPool.CherenkovThresholdInterface.threshold_regime_exact`,
  `LeanPool.CherenkovThresholdInterface.width_elimination_exact`,
  `LeanPool.CherenkovThresholdInterface.cone_yield_exact`,
  `LeanPool.CherenkovThresholdInterface.cross_readout_consistency`,
  `LeanPool.CherenkovThresholdInterface.width_identification`,
  `LeanPool.CherenkovThresholdInterface.monotonicity_exact`,
  `LeanPool.CherenkovThresholdInterface.interval_readout_bounds`,
  `LeanPool.CherenkovThresholdInterface.interval_width_bounds`,
  `LeanPool.CherenkovThresholdInterface.interval_common_width`,
  `LeanPool.CherenkovThresholdInterface.ramp_evolution`,
  `LeanPool.CherenkovThresholdInterface.accumulation_exact`,
  `LeanPool.CherenkovThresholdInterface.tolerance_attainment`,
  `LeanPool.CherenkovThresholdInterface.finite_arrival_obstruction`,
  `LeanPool.CherenkovThresholdInterface.driven_attainment`,
  `LeanPool.CherenkovThresholdInterface.width_regimes`,
  `LeanPool.CherenkovThresholdInterface.scaling_regimes`,
  `LeanPool.CherenkovThresholdInterface.degeneracy_obstruction`,
  `LeanPool.CherenkovThresholdInterface.falsification_kill_criteria`,
  `LeanPool.CherenkovThresholdInterface.capstone_cherenkov_threshold_interface`,
  `LeanPool.CherenkovThresholdInterface.layer_balance_zero`,
  `LeanPool.CherenkovThresholdInterface.layer_excess_range`,
  `LeanPool.CherenkovThresholdInterface.layer_threshold_range`
Tags: mathematical-physics, interface, falsification
MSC: 78A40
-/

/-! ## Scope of the source pin

The pinned Lean development proves the signed diagnostics. This port adds the
physical emission clauses to `cone_yield_exact`, `width_identification`,
`ramp_evolution`, `accumulation_exact`, and
`capstone_cherenkov_threshold_interface`.
-/
