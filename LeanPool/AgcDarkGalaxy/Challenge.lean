/-
Copyright (c) 2026 AgcDarkGalaxy contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcDarkGalaxy.ApertureIdentification
public import LeanPool.AgcDarkGalaxy.Basic
public import LeanPool.AgcDarkGalaxy.BeamAndMass
public import LeanPool.AgcDarkGalaxy.Falsification
public import LeanPool.AgcDarkGalaxy.InjectionRecovery
public import LeanPool.AgcDarkGalaxy.SurfaceBrightness
meta import LeanPoolLinters.Challenge

/-!
# AgcDarkGalaxy exercises

Statements for the registered model results.
-/

open LeanPool.AgcDarkGalaxy

challenge_pair

public theorem two_apertures_identify_challenge :
    ∀ {m m' q s s' a b : Rat}, 0 < m → 0 < m' → 0 < q → 0 < s → 0 < s' →
      0 < a → a < b →
      enclosedLight (luminosityOf m q) s a = enclosedLight (luminosityOf m' q) s' a →
      enclosedLight (luminosityOf m q) s b = enclosedLight (luminosityOf m' q) s' b →
      m = m' ∧ s = s' :=
  sorry

public theorem projected_threshold_iff_challenge :
    ∀ {lim m q k re a : Rat}, 0 < q → 0 < k → 0 < re → 0 < a →
      (lim ≤ surfaceBrightnessProj m q k re a ↔ a * thresholdMass lim q k re ≤ m) :=
  sorry

public theorem declared_inputs_consistent_challenge :
    hiMass / stellarMassLimit = 40
      ∧ 0 < stellarMassLimit ∧ stellarMassLimit < hiMass
      ∧ czFashi - czAlfalfa = 419 / 100
      ∧ czFashi - czAlfalfa < 5
      ∧ w50Alfalfa - w50Fashi = 7 / 100
      ∧ beamSeparationArcmin < fastBeamArcmin
      ∧ fastBeamArcmin < areciboBeamArcmin
      ∧ distanceMpc = 95
      ∧ hiRadiusKpc = 13
      ∧ neighbourSep2Kpc < neighbourSep1Kpc :=
  sorry

public theorem surface_brightness_scaling_challenge :
    ∀ {m q k re s : Rat}, q ≠ 0 → k ≠ 0 → re ≠ 0 → s ≠ 0 →
      surfaceBrightness (s * m) q k re
          = s * surfaceBrightness m q k re
        ∧ surfaceBrightness m (s * q) k re
          = surfaceBrightness m q k re / s
        ∧ surfaceBrightness m q k (s * re)
          = surfaceBrightness m q k re / s ^ 2
        ∧ surfaceBrightness (s ^ 2 * m) q k (s * re)
          = surfaceBrightness m q k re
        ∧ surfaceBrightness m q k (2 * re)
          = surfaceBrightness m q k re / 4 :=
  sorry

public theorem detection_threshold_iff_challenge :
    ∀ {lim m q k re : Rat}, 0 < q → 0 < k → 0 < re →
      (lim ≤ surfaceBrightness m q k re
          ↔ thresholdMass lim q k re ≤ m)
        ∧ (surfaceBrightness m q k re < lim
          ↔ m < thresholdMass lim q k re)
        ∧ thresholdMass lim q k (2 * re)
          = 4 * thresholdMass lim q k re
        ∧ thresholdMass lim (2 * q) k re
          = 2 * thresholdMass lim q k re
        ∧ surfaceBrightness (thresholdMass lim q k re) q k re
          = lim :=
  sorry

public theorem sb_nonidentifiability_challenge :
    ∀ {q k : Rat}, q ≠ 0 → k ≠ 0 →
      surfaceBrightness 9 q k 3 = surfaceBrightness 1 q k 1
        ∧ (9 : Rat) ≠ 1
        ∧ (¬ ∃ f : Rat → Rat, ∀ m re : Rat,
            f (surfaceBrightness m q k re) = m)
        ∧ (¬ ∃ g : Rat → Rat, ∀ m re : Rat,
            g (surfaceBrightness m q k re) = re) :=
  sorry

public theorem inclination_projection_bounds_challenge :
    ∀ {m q k re a a0 lim : Rat}, 0 < m → 0 < q → 0 < k → 0 < re → 0 < a0 → a0 ≤ a → a ≤ 1
      →
      surfaceBrightnessProj m q k re 1
          = surfaceBrightness m q k re
        ∧ surfaceBrightness m q k re
          ≤ surfaceBrightnessProj m q k re a
        ∧ surfaceBrightnessProj m q k re a
          ≤ surfaceBrightness m q k re / a0
        ∧ lim ≤ surfaceBrightnessProj
            (a * thresholdMass lim q k re) q k re a :=
  sorry

public theorem aperture_snr_scaling_challenge :
    ∀ {flux sigmaPix area t s : Rat}, sigmaPix ≠ 0 → 0 < area →
      snrSq (s * flux) sigmaPix area
          = s ^ 2 * snrSq flux sigmaPix area
        ∧ snrSq flux sigmaPix (s * area)
          = snrSq flux sigmaPix area / s
        ∧ (t ^ 2 ≤ snrSq flux sigmaPix area
          ↔ t ^ 2 * noiseSq sigmaPix area ≤ flux ^ 2)
        ∧ noiseSq sigmaPix (s * area)
          = s * noiseSq sigmaPix area :=
  sorry

public theorem completeness_grid_radius_dependence_challenge :
    completeness gridRe2M5e7I0 gridTrials = 5 / 6
      ∧ completeness gridRe4M5e7I0 gridTrials = 1 / 60
      ∧ completeness gridRe6M5e7I0 gridTrials = 0
      ∧ completeness gridRe2M5e7I0 gridTrials
          - completeness gridRe4M5e7I0 gridTrials = 49 / 60
      ∧ completeness gridRe6M1e8I60 gridTrials = 2 / 5
      ∧ completeness gridRe6M1e8I80 gridTrials = 3 / 10
      ∧ completeness gridRe4M1e8I0 gridTrials = 5 / 6
      ∧ InInterval 0 1
          (completeness gridRe4M5e7I60 gridTrials) :=
  sorry

public theorem completeness_bounds_challenge :
    ∀ {recovered recovered' trials p : Rat}, 0 ≤ recovered → 0 < trials → recovered ≤
      trials → recovered ≤ recovered' →
      InInterval 0 1 (completeness recovered trials)
        ∧ completeness recovered trials
          ≤ completeness recovered' trials
        ∧ p * (1 - p) / gridTrials ≤ 1 / 240
        ∧ completeness 0 trials = 0 :=
  sorry

public theorem beam_dilution_bounds_challenge :
    ∀ {sb src src' beam beam' : Rat}, 0 < sb → 0 < src → 0 < beam → src ≤ src' → beam ≤
      beam' →
      InInterval 0 1 (dilutionFactor src beam)
        ∧ dilutionFactor src src = 1 / 2
        ∧ dilutionFactor (2 * src) (2 * beam)
          = dilutionFactor src beam
        ∧ dilutionFactor src beam ≤ dilutionFactor src' beam
        ∧ dilutionFactor src beam' ≤ dilutionFactor src beam
        ∧ dilutedBrightness sb src beam < sb
        ∧ dilutionFactor src beam + dilutionFactor beam src
          = 1 :=
  sorry

public theorem beam_intersection_geometry_challenge :
    ∀ {k : Rat}, k ≠ 0 →
      searchArea k areciboBeamArcmin
          / searchArea k fastBeamArcmin = 49 / 36
        ∧ beamSeparationArcmin
          < areciboBeamArcmin / 2 + fastBeamArcmin / 2
        ∧ areciboBeamArcmin / 2 - fastBeamArcmin / 2
          < beamSeparationArcmin
        ∧ beamSeparationArcmin < fastBeamArcmin
        ∧ fastBeamArcmin < areciboBeamArcmin :=
  sorry

public theorem hi_to_stellar_lower_bound_challenge :
    ∀ {star : Rat}, 0 < star →
      (star ≤ stellarMassLimit → 40 ≤ hiToStellar hiMass star)
        ∧ (star ≤ 2 * stellarMassLimit
          → 20 ≤ hiToStellar hiMass star)
        ∧ (star ≤ 4 * stellarMassLimit
          → 10 ≤ hiToStellar hiMass star)
        ∧ (star ≤ 8 * stellarMassLimit
          → 5 ≤ hiToStellar hiMass star)
        ∧ hiMass / stellarMassLimit = 40 :=
  sorry

public theorem dynamical_and_relhic_fences_challenge :
    ∀ {star : Rat}, star ≤ stellarMassLimit →
      hiMass / dynamicalMassEdgeOn = 4 / 11
        ∧ stellarMassLimit / dynamicalMassEdgeOn = 1 / 110
        ∧ (hiMass + star) / dynamicalMassEdgeOn ≤ 41 / 110
        ∧ hiMass / relhicHiCeiling = 2000 / 3
        ∧ w50Alfalfa / relhicW50 = 17 / 4
        ∧ hiMass < dynamicalMassEdgeOn :=
  sorry

public theorem pinpoint_search_area_shrink_challenge :
    ∀ {k : Rat}, k ≠ 0 →
      searchArea k fashiPriorArcmin
          / searchArea k pinpointScenarioArcmin = 324
        ∧ searchArea k (areciboBeamArcmin / 2)
          / searchArea k pinpointScenarioArcmin = 441
        ∧ pinpointScenarioArcmin < fashiPriorArcmin
        ∧ fashiPriorArcmin = fastBeamArcmin / 2 :=
  sorry

public theorem deterministic_detection_thresholds_challenge :
    ∀ {lim m q k re flux sigmaPix area : Rat}, 0 < q → 0 < k → 0 < re → sigmaPix ≠ 0 → 0 <
      area →
      (surfaceBrightness m q k re < lim
          → m < thresholdMass lim q k re)
        ∧ (lim ≤ surfaceBrightness m q k re
          → thresholdMass lim q k re ≤ m)
        ∧ thresholdMass lim q k (2 * re)
          = 4 * thresholdMass lim q k re
        ∧ completeness gridRe6M1e8I60 gridTrials < 1 / 2
        ∧ (25 ≤ snrSq flux sigmaPix area
          ↔ 25 * noiseSq sigmaPix area ≤ flux ^ 2)
        ∧ (PositiveEmissionRecovery flux sigmaPix area
          ↔ 0 < flux ∧ 25 * noiseSq sigmaPix area ≤ flux ^ 2) :=
  sorry

public theorem agc_capstone_fence_challenge :
    ∀ {q k sb src beam lim re star : Rat}, 0 < q → 0 < k → 0 < sb → 0 < src → 0 <
      beam → 0 < star →
      (star ≤ stellarMassLimit → 40 ≤ hiToStellar hiMass star)
        ∧ (star ≤ 4 * stellarMassLimit
          → 10 ≤ hiToStellar hiMass star)
        ∧ (¬ ∃ f : Rat → Rat, ∀ m re' : Rat,
            f (surfaceBrightness m q k re') = m)
        ∧ (¬ ∃ g : Rat → Rat, ∀ m re' : Rat,
            g (surfaceBrightness m q k re') = re')
        ∧ completeness gridRe2M5e7I0 gridTrials = 5 / 6
        ∧ completeness gridRe4M5e7I0 gridTrials = 1 / 60
        ∧ completeness gridRe6M5e7I0 gridTrials = 0
        ∧ dilutedBrightness sb src beam < sb
        ∧ searchArea k fashiPriorArcmin
            / searchArea k pinpointScenarioArcmin = 324
        ∧ thresholdMass lim q k (2 * re)
          = 4 * thresholdMass lim q k re
        ∧ hiMass / relhicHiCeiling = 2000 / 3 :=
  sorry

public theorem followup_scenario_comparisons_challenge :
    ∀ {k : Rat}, k ≠ 0 →
      apertureSnrGRe2 < 1
        ∧ apertureSnrGRe6 < 0
        ∧ completeness gridRe6M1e8I60 gridTrials < 1 / 2
        ∧ completeness gridRe4M5e7I60 gridTrials < 1 / 2
        ∧ searchArea k fashiPriorArcmin
            / searchArea k pinpointScenarioArcmin = 324
        ∧ searchArea k (areciboBeamArcmin / 2)
            / searchArea k pinpointScenarioArcmin = 441 :=
  sorry
