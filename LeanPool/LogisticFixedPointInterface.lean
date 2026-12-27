/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LogisticFixedPointInterface.Attainment
public import LeanPool.LogisticFixedPointInterface.Basic
public import LeanPool.LogisticFixedPointInterface.Evolution
public import LeanPool.LogisticFixedPointInterface.Falsification
public import LeanPool.LogisticFixedPointInterface.Interval
public import LeanPool.LogisticFixedPointInterface.Regimes

/-!
# Fixed-point tracking for a width-driven logistic map

Source: url:https://github.com/malahydeal/lean-pool/tree/faf4b7f8f475cdb10dc16d7cda4e1b8e0793f53c/LeanPool/LogisticFixedPointInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.LogisticFixedPointInterface.logistic_profile_exact`,
  `LeanPool.LogisticFixedPointInterface.regime_exact`,
  `LeanPool.LogisticFixedPointInterface.width_stabilizes_then_extinguishes`,
  `LeanPool.LogisticFixedPointInterface.cross_readout_consistency`,
  `LeanPool.LogisticFixedPointInterface.width_identification`,
  `LeanPool.LogisticFixedPointInterface.monotonicity_exact`,
  `LeanPool.LogisticFixedPointInterface.interval_readout_bounds`,
  `LeanPool.LogisticFixedPointInterface.interval_width_bounds`,
  `LeanPool.LogisticFixedPointInterface.interval_common_width`,
  `LeanPool.LogisticFixedPointInterface.orbit_evolution_exact`,
  `LeanPool.LogisticFixedPointInterface.width_ramp_evolution`,
  `LeanPool.LogisticFixedPointInterface.width_ramp_tracks_fixed_point`,
  `LeanPool.LogisticFixedPointInterface.invariant_and_accumulation`,
  `LeanPool.LogisticFixedPointInterface.tolerance_attainment`,
  `LeanPool.LogisticFixedPointInterface.finite_arrival_obstruction`,
  `LeanPool.LogisticFixedPointInterface.driven_attainment`,
  `LeanPool.LogisticFixedPointInterface.width_regimes`,
  `LeanPool.LogisticFixedPointInterface.scaling_regimes`,
  `LeanPool.LogisticFixedPointInterface.degeneracy_obstruction`,
  `LeanPool.LogisticFixedPointInterface.falsification_kill_criteria`,
  `LeanPool.LogisticFixedPointInterface.capstone_logistic_fixed_point_interface`
Tags: mathematical-physics, interface, falsification
MSC: 37E05, 92D25
-/

/-! ## Mathematical overview

The update uses the classical logistic map studied by Robert M. May
(DOI 10.1038/261459a0) with a width-dependent effective parameter.
The frozen results classify the nonzero fixed point, including local
repulsion above parameter three. The width-ramp result keeps an orbit that starts inside a uniformly
contracting moving tube inside it when the drift fits the contraction margin.
It bounds the error relative to the moving fixed point.
For known positive parameters, the interval results give sharp
width bounds from ordered positive readout bands.

The project card and formalization manifest record the pinned original
Lean source, the reviewed tracking proof, and prior attenuation results.
-/
