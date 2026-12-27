/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYSpinPerihelion.Attainment
public import LeanPool.PlanetYSpinPerihelion.Basic
public import LeanPool.PlanetYSpinPerihelion.Evolution
public import LeanPool.PlanetYSpinPerihelion.Falsification
public import LeanPool.PlanetYSpinPerihelion.Obstruction
public import LeanPool.PlanetYSpinPerihelion.Observation

/-!
# Perihelion reconstruction in a rational Planet Y model

Source: url:https://github.com/malahydeal/lean-pool/tree/451043a44dd3c87cf74a9b2444c77403649480f4/LeanPool/PlanetYSpinPerihelion
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.PlanetYSpinPerihelion.orbit_distance_recovers_perihelion`,
  `LeanPool.PlanetYSpinPerihelion.orbit_distance_perihelion_stability`,
  `LeanPool.PlanetYSpinPerihelion.orbit_distance_identifiability_iff`,
  `LeanPool.PlanetYSpinPerihelion.stationary_orbit_distance_ambiguity`,
  `LeanPool.PlanetYSpinPerihelion.paired_distance_reconstruction`,
  `LeanPool.PlanetYSpinPerihelion.paired_distance_identifies_perihelion`,
  `LeanPool.PlanetYSpinPerihelion.paired_distance_perihelion_stability`,
  `LeanPool.PlanetYSpinPerihelion.paired_distance_perihelion_stability_sharp`,
  `LeanPool.PlanetYSpinPerihelion.perihelion_minimax_no_predictor`,
  `LeanPool.PlanetYSpinPerihelion.perihelion_attainment_and_example`,
  `LeanPool.PlanetYSpinPerihelion.perihelion_aphelion_bounds`,
  `LeanPool.PlanetYSpinPerihelion.evolve_closed_form`,
  `LeanPool.PlanetYSpinPerihelion.step_invertible_phases_never_merge`,
  `LeanPool.PlanetYSpinPerihelion.readout_trajectory_blind`,
  `LeanPool.PlanetYSpinPerihelion.kepler_period_and_mean_motion_window`,
  `LeanPool.PlanetYSpinPerihelion.current_distance_phase_obstruction`,
  `LeanPool.PlanetYSpinPerihelion.vis_viva_speed_not_determined`,
  `LeanPool.PlanetYSpinPerihelion.spin_axis_antipodal_no_predictor`,
  `LeanPool.PlanetYSpinPerihelion.spin_axis_attainment_every_direction`,
  `LeanPool.PlanetYSpinPerihelion.spin_rate_sign_free_and_phase`,
  `LeanPool.PlanetYSpinPerihelion.spin_rate_error_unbounded_no_predictor`,
  `LeanPool.PlanetYSpinPerihelion.declared_record_candidate_only`,
  `LeanPool.PlanetYSpinPerihelion.falsification_criteria_disjoint_capstone`
Tags: mathematical-physics, planetary-science, discrete-dynamics, attainment, identifiability
MSC: 85A04, 62F03
-/

/-!
## Model and observations

The basic readout supplies rational mass, semimajor axis, and inclination.
At that readout the modeled perihelion fills `(0, a]`, and every prediction
misses an admissible value by at least `a/2`. The fixed samples at factors
`1/2` and `-1/2` recover semimajor axis and perihelion with sharp error factor two.
Their affine interpolation uses the pooled result in `LeanPool.ScaleBridge.ThreeFront`.

The evolving observation samples the chart at orbital phases produced by the
prescribed phase step. Given semimajor axis, two distances recover perihelion
exactly when the phases are separated. The error amplification is at most
two divided by the absolute phase separation. Zero phase step can leave
perihelion ambiguous even with every distance sample. The distance
interpretation is for chart phases in `[-1, 1]`.

The published Figure 3 of Siraj, Chyba and Tremaine (2025) supplies the
illustrative tuple `(0.1, 130, 120, 10)` in Earth masses, AU, AU, and degrees.
The spin-axis update is linear, and unit coefficients preserve antipodal
unit directions. The separate significance capstone assumes an abstract
resolution proposition.
-/
