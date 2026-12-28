/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LostPlanetBreakup.Attainment
public import LeanPool.LostPlanetBreakup.Basic
public import LeanPool.LostPlanetBreakup.DistanceInference
public import LeanPool.LostPlanetBreakup.Evolution
public import LeanPool.LostPlanetBreakup.Falsification
public import LeanPool.LostPlanetBreakup.Regimes

/-!
# Threshold-gated shedding and rational solar distance inference

Source: url:https://github.com/malahydeal/lean-pool/tree/e8b420d448f5470b8053d97972ee117347fddd53/LeanPool/LostPlanetBreakup
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.LostPlanetBreakup.threshold_linked_shedding`,
  `LeanPool.LostPlanetBreakup.known_distance_relations`,
  `LeanPool.LostPlanetBreakup.distance_alone_stabilizes`,
  `LeanPool.LostPlanetBreakup.hesitance_breakup_threshold`,
  `LeanPool.LostPlanetBreakup.push_out_evolution`,
  `LeanPool.LostPlanetBreakup.sigma_drift_evolution`,
  `LeanPool.LostPlanetBreakup.intact_mass_shedding_evolution`,
  `LeanPool.LostPlanetBreakup.fragment_cascade_conservation`,
  `LeanPool.LostPlanetBreakup.driven_attainment`, `LeanPool.LostPlanetBreakup.retention_comparison`,
  `LeanPool.LostPlanetBreakup.positive_distance_identifiability_obstruction`,
  `LeanPool.LostPlanetBreakup.sigma_identification_from_margin`,
  `LeanPool.LostPlanetBreakup.falsification_kill_criteria`,
  `LeanPool.LostPlanetBreakup.capstone_lost_planet_breakup`,
  `LeanPool.LostPlanetBreakup.distance_from_flux_tide`,
  `LeanPool.LostPlanetBreakup.calibrated_flux_tide_feasible_iff`,
  `LeanPool.LostPlanetBreakup.uncalibrated_flux_tide_at_distance`,
  `LeanPool.LostPlanetBreakup.push_flux_tide_scale_invariance`,
  `LeanPool.LostPlanetBreakup.shifted_flux_tide_parameters`,
  `LeanPool.LostPlanetBreakup.shifted_flux_tide_feasible_iff`
Tags: mathematical-physics, celestial-mechanics, interface, falsification
MSC: 85A05, 70F15
-/

/-!
The width model applies a prescribed retention step above its threshold.
The solar readouts give an independent distance inference problem. At
fixed source inputs, their different powers of distance yield a rational
consistency test. With unknown luminosity and solar mass, two measurements
of both readouts at a known positive additive shift determine the source
parameters and the initial distance when compatible. The prescribed
multiplicative push-out preserves a joint scaling symmetry.
-/
