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
public import LeanPool.CherenkovThresholdInterface.Regimes

/-!
# Cherenkov threshold interface: width-softened index excess
Source: https://github.com/malahydeal/lean-pool
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.CherenkovThresholdInterface.profile_exact`,
  `LeanPool.CherenkovThresholdInterface.threshold_regime_exact`,
  `LeanPool.CherenkovThresholdInterface.cone_yield_complement`,
  `LeanPool.CherenkovThresholdInterface.width_recovery_from_threshold`,
  `LeanPool.CherenkovThresholdInterface.width_recovery_from_load`,
  `LeanPool.CherenkovThresholdInterface.kill_criterion`,
  `LeanPool.CherenkovThresholdInterface.interval_sharp_bounds`,
  `LeanPool.CherenkovThresholdInterface.width_scaling_law`,
  `LeanPool.CherenkovThresholdInterface.finite_kill_time`,
  `LeanPool.CherenkovThresholdInterface.no_finite_exact_arrival`,
  `LeanPool.CherenkovThresholdInterface.regime_classification`,
  `LeanPool.CherenkovThresholdInterface.attainment_interval`,
  `LeanPool.CherenkovThresholdInterface.width_monotone_readouts`,
  `LeanPool.CherenkovThresholdInterface.evolution_load_dynamics`,
  `LeanPool.CherenkovThresholdInterface.falsification_criterion`,
  `LeanPool.CherenkovThresholdInterface.challenge_obstruction`,
  `LeanPool.CherenkovThresholdInterface.submission_bundle`,
  `LeanPool.CherenkovThresholdInterface.known_relation_interface`,
  `LeanPool.CherenkovThresholdInterface.declared_inputs_only`,
  `LeanPool.CherenkovThresholdInterface.capstone_cherenkov_threshold_interface`
Tags: mathematical-physics, interface, falsification
MSC: 78A40
-/
