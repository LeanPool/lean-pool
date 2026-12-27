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

/-!
# Planet Y orbit region: coordinate obstruction and ring attainment

Source: doi:10.5281/zenodo.25661461, url:https://github.com/malahydeal/lean-pool/tree/malahydeal/planet-y-orbit-region
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.PlanetYOrbitRegion.evolve_closed_form`, `LeanPool.PlanetYOrbitRegion.coordinate_evolve_and_norm`, `LeanPool.PlanetYOrbitRegion.readout_trajectory_phase_blind`, `LeanPool.PlanetYOrbitRegion.antipodal_separation_preserved`, `LeanPool.PlanetYOrbitRegion.no_coordinate_predictor_from_exact_readout`, `LeanPool.PlanetYOrbitRegion.predictor_minimax_lower_bound`, `LeanPool.PlanetYOrbitRegion.ring_attainment`, `LeanPool.PlanetYOrbitRegion.orbit_region_characterization`, `LeanPool.PlanetYOrbitRegion.driven_coordinate_attainment`, `LeanPool.PlanetYOrbitRegion.window_nonidentifiability`, `LeanPool.PlanetYOrbitRegion.phase_resolving_datum_necessary`, `LeanPool.PlanetYOrbitRegion.step_invertible`, `LeanPool.PlanetYOrbitRegion.declared_record_not_a_point`, `LeanPool.PlanetYOrbitRegion.falsification_criteria_disjoint_and_declared`, `LeanPool.PlanetYOrbitRegion.capstone_planet_y_orbit_region`
Tags: mathematical-physics, planetary-science, discrete-dynamics, attainment, identifiability
MSC: 85A04, 62F03
-/

/-!
## Overview

Candidate only. No discovery claim. The warp is not
robust. Claims only what Lean proves. No added
numbers: declared inputs are the existing Planet Y
record, and every other number is derived.

The question: is a coordinate prediction for the
hypothetical Planet Y defensible from the warp
record, or only an orbit region? The record gives a
plane (reproduced inclination `13.28` degrees, node
`117.94` degrees, `2.714` sigma on the paper sample;
every independent SBDynT-like tier below the `2`
sigma floor) and a perturber window (mass `0.06` to
`1` Earth masses, radius `100` to `200` AU,
inclination at least `10` degrees), from Siraj,
Chyba and Tremaine (2025), arXiv:2508.14156,
doi:10.1093/mnrasl/slaf091, and the 2026-12-26
reproduction and stress test. It gives no orbital
phase.

Headline content: a specified evolution rotates the
phase while the tilt deviation precesses and
contracts, with exact closed form; the readout
trajectory (exact tilt, radius, and mass) is
phase-blind at every time; antipodal states keep
identical readouts, opposite coordinates, and exact
separation under evolution; no function of the exact
readout is the coordinate on every valid state;
every point prediction misses one antipodal
alternative by at least the squared declared minimum
radius; the whole ring at every window radius and
mass is attained, the forced-plane region is exactly
the window annulus, and any target direction is
attained at any prescribed time by explicit initial
phase; radius and mass are window quantities from
the warp alone; a phase-resolving datum is necessary
for any coordinate claim; defensible and killed
criteria are disjoint and the declared record, at
candidate-level significance with every tier below
the floor and no phase datum, supports the region
and not a point.

## Fences

Retention, rotations, and the forced plane are
declared model inputs, not derived constants and not
observations. The orbit is circular in the model;
eccentricity, argument of perihelion, and mean
anomaly are absent from the known record and would
only widen the region, so the circular case is the
strong form of the obstruction. Coordinates are in
the orbital-plane basis; linear projection to sky
coordinates maps antipodes to antipodes. The
classifier behind the declared tiers is SBDynT-like,
not official SBDynT, mismatch both ways; nothing
here refutes the paper. Official SBDynT plus Rubin
growth decides the warp; only a detection decides
the coordinate. No naming right, priority, or
discovery is asserted.

Background: Joe Bolle, Planet Y stress-test record,
Zenodo DOI 10.5281/zenodo.25661461 (CC BY background
record, distinct from this Apache-2.0 Lean source), and
main paper, Zenodo DOI 10.5281/zenodo.24525538
(CC BY 4.0 background record, distinct from this
Apache-2.0 Lean source by Joe Bolle and Kai). The
wider programme's C19 lattice foundation is Greg D.
Partin's construction (c19-core, MIT-licensed),
credited distinctly; Partin is not a coauthor here,
no C19 code is imported or copied, no C19 result is
used, and no derivation from C19 is claimed.

Overlap fence. PlanetYWarp proves the static record
and PlanetYWarpEvolution proves significance
accumulation and classifier filtering. This project
re-proves none of their mains. Its object is
identifiability of position under phase rotation at
fixed plane: phase-blind readout trajectories,
antipodal separation preserved, non-existence of a
coordinate predictor, minimax lower bound, ring and
annulus attainment, and necessity of a
phase-resolving datum.
-/
