/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYOrbitRegion.Attainment
public import LeanPool.PlanetYOrbitRegion.Basic
public import LeanPool.PlanetYOrbitRegion.Evolution
public import LeanPool.PlanetYOrbitRegion.Falsification
public import LeanPool.PlanetYOrbitRegion.Obstruction
public import LeanPool.PlanetYOrbitRegion.PhaseObservations

/-!
# Planet Y orbit region: phase inference from two projections

Source: url:https://github.com/malahydeal/lean-pool/tree/3ca0bc71197db3ea28c19cc2b8948c62198d0025/LeanPool/PlanetYOrbitRegion
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.PlanetYOrbitRegion.phase_samples_identify_initial`,
  `LeanPool.PlanetYOrbitRegion.phase_samples_feasible_iff`,
  `LeanPool.PlanetYOrbitRegion.singular_phase_samples_fiber`,
  `LeanPool.PlanetYOrbitRegion.evolve_closed_form`,
  `LeanPool.PlanetYOrbitRegion.coordinate_evolve_and_norm`,
  `LeanPool.PlanetYOrbitRegion.readout_trajectory_phase_blind`,
  `LeanPool.PlanetYOrbitRegion.antipodal_separation_preserved`,
  `LeanPool.PlanetYOrbitRegion.no_coordinate_predictor_from_exact_readout`,
  `LeanPool.PlanetYOrbitRegion.predictor_minimax_lower_bound`,
  `LeanPool.PlanetYOrbitRegion.ring_attainment`,
  `LeanPool.PlanetYOrbitRegion.orbit_region_characterization`,
  `LeanPool.PlanetYOrbitRegion.driven_coordinate_attainment`,
  `LeanPool.PlanetYOrbitRegion.tilt_attainment_only_from_forced`,
  `LeanPool.PlanetYOrbitRegion.window_nonidentifiability`,
  `LeanPool.PlanetYOrbitRegion.phase_resolving_datum_necessary`,
  `LeanPool.PlanetYOrbitRegion.step_invertible`,
  `LeanPool.PlanetYOrbitRegion.declared_record_not_a_point`,
  `LeanPool.PlanetYOrbitRegion.falsification_criteria_disjoint_and_declared`,
  `LeanPool.PlanetYOrbitRegion.capstone_planet_y_orbit_region`
Tags: mathematical-physics, planetary-science, discrete-dynamics, attainment, identifiability
MSC: 85A04, 62F03
-/

/-!
## Overview

This rational circular-orbit model is motivated by the Planet Y candidate.
It adopts 100 to 200 AU as a circular radius window and 0.06 to 1 Earth masses
as a mass window. The forced tilt, rotations, retention, and phase are
declared model inputs. Phase evolves separately from the exact readout of
tilt, radius, and mass. Tilt deviation contracts when the tilt rotation is
unit and the retention magnitude is less than one.

Two extra measurements of the same orbital-plane projection, normalized by
the known radius, can recover the initial phase at a nonsingular sampling lag.
The reconstructed vector must have rational coordinates and unit norm. At a
singular lag, the later projection must agree with the intervening rotation.
The remaining candidates come from the two reflected rational unit completions
of the first projection.

Antipodal phases have identical readout trajectories and opposite coordinates.
For any point prediction, at least one antipodal alternative is at squared
distance at least the squared radius. The coordinate lies in the
orbital-plane basis. For each rational radius in the window, all rational
unit directions are attained. At the forced tilt the attainable rational
vectors are exactly those whose squared norm is the square of a rational
radius in the window. These results concern the specified model and do not
infer a sky region or orbital elements from the observations.

The significance inequalities check supplied inputs, including 1.19 sigma
for the 80–400 AU any-clone non-librating tier.
[Joe Bolle's stress-test table](https://zenodo.org/records/25661461/files/03-planet-y.md?download=1)

Siraj, Chyba and Tremaine
(2025), arXiv:2508.14156, supplies background for the window. Bolle's main paper
(Zenodo DOI 10.5281/zenodo.24525538) and Greg D. Partin's MIT-licensed C19Core
supply separate background. This development studies phase identifiability,
alongside the warp-plane and classifier results in the related Planet Y work.
-/
