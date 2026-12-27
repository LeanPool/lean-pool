/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LostPlanetBreakup.Attainment
public import LeanPool.LostPlanetBreakup.Basic
public import LeanPool.LostPlanetBreakup.Evolution
public import LeanPool.LostPlanetBreakup.Falsification
public import LeanPool.LostPlanetBreakup.Regimes

/-!
# Threshold-gated shedding in a rational tidal and width model

Source: url:https://github.com/malahydeal/lean-pool/tree/e8b420d448f5470b8053d97972ee117347fddd53/LeanPool/LostPlanetBreakup
Authors: Joe Bolle, Kai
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
  `LeanPool.LostPlanetBreakup.capstone_lost_planet_breakup`
Tags: mathematical-physics, celestial-mechanics, interface, falsification
MSC: 85A05, 70F15
-/
