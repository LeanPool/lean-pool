/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ClusterCollisionOffset.Attainment
public import LeanPool.ClusterCollisionOffset.Basic
public import LeanPool.ClusterCollisionOffset.Evolution
public import LeanPool.ClusterCollisionOffset.Falsification
public import LeanPool.ClusterCollisionOffset.Observation
public import LeanPool.ClusterCollisionOffset.Regimes

/-!
# Separation and drag from samples of a cluster collision model

Source: url:https://github.com/malahydeal/lean-pool/tree/5e7c8f8fb3def2a354ae9b0c6911cea089ecfe56/LeanPool/ClusterCollisionOffset
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.ClusterCollisionOffset.known_centroid_relations`,
  `LeanPool.ClusterCollisionOffset.offset_sign_regimes`,
  `LeanPool.ClusterCollisionOffset.evolution_closed_forms`,
  `LeanPool.ClusterCollisionOffset.offset_evolution`,
  `LeanPool.ClusterCollisionOffset.separation_attainment`,
  `LeanPool.ClusterCollisionOffset.stopping_distance_attainment`,
  `LeanPool.ClusterCollisionOffset.driven_attainment`,
  `LeanPool.ClusterCollisionOffset.mass_dominance_regimes`,
  `LeanPool.ClusterCollisionOffset.drag_regimes`, `LeanPool.ClusterCollisionOffset.speed_regimes`,
  `LeanPool.ClusterCollisionOffset.eventual_separation_growth`,
  `LeanPool.ClusterCollisionOffset.identification_from_two_offsets`,
  `LeanPool.ClusterCollisionOffset.identification_obstructions`,
  `LeanPool.ClusterCollisionOffset.falsification_kill_criteria`,
  `LeanPool.ClusterCollisionOffset.capstone_cluster_collision_offset`,
  `LeanPool.ClusterCollisionOffset.separation_samples_inverse`,
  `LeanPool.ClusterCollisionOffset.separation_samples_feasible_iff`,
  `LeanPool.ClusterCollisionOffset.separation_samples_stability`
Tags: mathematical-physics, gravitation, interface, falsification
MSC: 85A05, 35L05
-/

/-!
# Cluster separation and drag

The rational model assumes a mass-weighted barycenter, constant sector speed and geometric
gas retention. Both positions start at zero, and the equal-initial-speed regime gives
nondecreasing separation and gas offset. The gas is bounded above by its stopping distance.
Under the stated positive sector speed and retention conditions the separation eventually
strictly exceeds each target.

The first three signed separations determine retention and both initial speeds under an
exact feasibility test. The recovered parameters satisfy linear error bounds between
feasible fits when the reference first second difference and retention gap stay positive
and the comparison gas speed is bounded. A single gas offset leaves the mass ratio and
fraction undetermined. One separation at tick two also leaves retention undetermined.

Clowe and collaborators use weak lensing for the projected mass peaks and Chandra
X-ray imaging for the plasma peaks in 1E0657-558 (arXiv:astro-ph/0608407). The barycenter
relation and drag recurrence are assumptions
of the rational model. The original Lean source is credited to Joe Bolle and Kai, and
Codex added the multiple-sample inverse. Greg D. Partin is credited for the C19 background.
-/
