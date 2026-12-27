/-
Copyright (c) 2026 AgcDarkGalaxy contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcDarkGalaxy.BeamAndMass

/-!
# Deterministic detection thresholds and follow-up geometry

A deterministic surface-brightness cut gives a mass threshold at fixed
radius and mass-to-light ratio. Separate inequalities give the stipulated
aperture readings, grid fractions, and the area change in a 5-arcsecond
localization scenario. Monaci et al. (2026), section 4, propose spatially
resolved H I and deeper optical imaging. The area calculation quantifies
one consequence of localization under a prescribed search-area model.
-/

namespace LeanPool.AgcDarkGalaxy

public section

/-! ## Pinpoint search-area shrink -/

/-- Declared scenario pinpoint radius: 5 arcseconds, written
in arcminutes as `1 / 12`. Scenario input for the square
law, not a measured or promised interferometric accuracy. -/
@[expose] def pinpointScenarioArcmin : Rat := 1 / 12

/-- Declared FASHI counterpart prior radius 1.5 arcmin
(94 percent of FASHI counterparts within it, per the
paper). Declared input: Monaci et al. 2026. -/
@[expose] def fashiPriorArcmin : Rat := 3 / 2

theorem pinpoint_shrink_vs_fashi_prior {k : Rat}
    (hk : k ≠ 0) :
    searchArea k fashiPriorArcmin
        / searchArea k pinpointScenarioArcmin = 324 := by
  unfold searchArea fashiPriorArcmin pinpointScenarioArcmin
  grind

theorem pinpoint_shrink_vs_arecibo_radius {k : Rat}
    (hk : k ≠ 0) :
    searchArea k (areciboBeamArcmin / 2)
        / searchArea k pinpointScenarioArcmin = 441 := by
  unfold searchArea areciboBeamArcmin pinpointScenarioArcmin
  grind

theorem pinpoint_shrink_vs_fast_radius {k : Rat}
    (hk : k ≠ 0) :
    searchArea k (fastBeamArcmin / 2)
        / searchArea k pinpointScenarioArcmin = 324 := by
  unfold searchArea fastBeamArcmin pinpointScenarioArcmin
  grind

/-- General square law for search area: shrinking radius by
factor `s` shrinks area by `s ^ 2`, and the area ratio of
two declared radii is the squared radius ratio. -/
theorem search_area_shrink_law {k r r' s : Rat}
    (hk : k ≠ 0) (hr' : r' ≠ 0) :
    searchArea k r / searchArea k r' = (r / r') ^ 2
      ∧ searchArea k (s * r) = s ^ 2 * searchArea k r := by
  exact ⟨searchArea_ratio hk hr', searchArea_scaling⟩

/-- Exposure bookkeeping in the declared model: at fixed
total exposure spread uniformly, exposure per unit area
scales as inverse search area, so the pinpoint scenario
concentrates exposure per unit area by the same factor 324
against the FASHI prior. Uniform-spread model only. -/
theorem exposure_per_area_gain {exposure k : Rat}
    (hk : k ≠ 0) (hexp : exposure ≠ 0) :
    (exposure / searchArea k pinpointScenarioArcmin)
        / (exposure / searchArea k fashiPriorArcmin) = 324 := by
  unfold searchArea fashiPriorArcmin pinpointScenarioArcmin
  grind

/-- Search-area ratios for the declared 5-arcsecond localization scenario. -/
theorem pinpoint_search_area_shrink {k : Rat} (hk : k ≠ 0) :
    searchArea k fashiPriorArcmin
        / searchArea k pinpointScenarioArcmin = 324
      ∧ searchArea k (areciboBeamArcmin / 2)
        / searchArea k pinpointScenarioArcmin = 441
      ∧ pinpointScenarioArcmin < fashiPriorArcmin
      ∧ fashiPriorArcmin = fastBeamArcmin / 2 := by
  refine ⟨pinpoint_shrink_vs_fashi_prior hk,
    pinpoint_shrink_vs_arecibo_radius hk, ?_, ?_⟩
  · unfold pinpointScenarioArcmin fashiPriorArcmin
    grind
  · unfold fashiPriorArcmin fastBeamArcmin
    grind

/-! ## Detection and non-detection decision thresholds -/

/-- In the deterministic threshold model, brightness below the cut
implies mass below the threshold for the fixed radius and mass-to-light ratio. -/
theorem nondetection_below_threshold
    {lim m q k re : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re)
    (hnd : surfaceBrightness m q k re < lim) :
    m < thresholdMass lim q k re :=
  (lt_threshold_iff hq hk hre).mp hnd

theorem detection_above_curve {lim m q k re : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re)
    (hdet : lim ≤ surfaceBrightness m q k re) :
    thresholdMass lim q k re ≤ m :=
  (threshold_le_iff hq hk hre).mp hdet

/-- Masses between the two thresholds meet the cut at the smaller radius
and fall below it at the doubled radius. -/
theorem nondetection_radius_gap {lim q k re m : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re)
    (_hlim : 0 < lim)
    (hlo : thresholdMass lim q k re ≤ m)
    (hhi : m < thresholdMass lim q k (2 * re)) :
    lim ≤ surfaceBrightness m q k re
      ∧ surfaceBrightness m q k (2 * re) < lim
      ∧ thresholdMass lim q k (2 * re)
        = 4 * thresholdMass lim q k re := by
  have hquad : thresholdMass lim q k (2 * re)
      = 4 * thresholdMass lim q k re := by
    have h := thresholdMass_radius_scaling (s := 2)
      (lim := lim) (q := q) (k := k) (re := re)
    grind
  exact ⟨(threshold_le_iff hq hk hre).mpr hlo,
    (lt_threshold_iff hq hk (by grind)).mpr hhi, hquad⟩

/-- Three stipulated cells have recovery fractions below one half, and one
has a fraction above one half. The unrecovered fraction is three fifths
in the stipulated radius-6 kpc, 10 ^ 8 solar mass, 60-degree cell. -/
theorem stipulated_low_completeness :
    completeness gridRe6M1e8I60 gridTrials < 1 / 2
      ∧ completeness gridRe6M1e8I80 gridTrials < 1 / 2
      ∧ completeness gridRe4M5e7I60 gridTrials < 1 / 2
      ∧ 1 / 2 < completeness gridRe2M5e7I0 gridTrials
      ∧ 1 - completeness gridRe6M1e8I60 gridTrials = 3 / 5 := by
  unfold completeness gridRe6M1e8I60 gridRe6M1e8I80
    gridRe4M5e7I60 gridRe2M5e7I0 gridTrials
  grind

/-- Magnitude cut at five in squared form, together with the two stipulated
signed readings being below five. -/
theorem snr_decision_threshold {flux sigmaPix area : Rat}
    (hs : sigmaPix ≠ 0) (ha : 0 < area) :
    (25 ≤ snrSq flux sigmaPix area
        ↔ 25 * noiseSq sigmaPix area ≤ flux ^ 2)
      ∧ apertureSnrGRe2 < 5
      ∧ apertureSnrGRe6 < 5 := by
  have h : (5 : Rat) ^ 2 ≤ snrSq flux sigmaPix area
      ↔ (5 : Rat) ^ 2 * noiseSq sigmaPix area ≤ flux ^ 2 :=
    snrSq_threshold_iff hs ha
  refine ⟨?_, ?_, ?_⟩
  · grind
  · unfold apertureSnrGRe2; grind
  · unfold apertureSnrGRe6; grind

/-- A positive-emission recovery has positive flux and a squared
signal-to-noise magnitude of at least 25. -/
@[expose] def PositiveEmissionRecovery (flux sigmaPix area : Rat) : Prop :=
  0 < flux ∧ 25 ≤ snrSq flux sigmaPix area

theorem positive_emission_recovery_iff {flux sigmaPix area : Rat}
    (hs : sigmaPix ≠ 0) (ha : 0 < area) :
    PositiveEmissionRecovery flux sigmaPix area ↔
      0 < flux ∧ 25 * noiseSq sigmaPix area ≤ flux ^ 2 :=
  and_congr Iff.rfl (snr_decision_threshold hs ha).1

/-- Deterministic brightness and squared magnitude cuts, the signed
positive-emission condition, and a stipulated recovery fraction. -/
theorem deterministic_detection_thresholds {lim m q k re flux sigmaPix area : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re)
    (hs : sigmaPix ≠ 0) (ha : 0 < area) :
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
        ↔ 0 < flux ∧ 25 * noiseSq sigmaPix area ≤ flux ^ 2) := by
  have hquad : thresholdMass lim q k (2 * re)
      = 4 * thresholdMass lim q k re := by
    have h := thresholdMass_radius_scaling (s := 2)
      (lim := lim) (q := q) (k := k) (re := re)
    grind
  exact ⟨fun h => nondetection_below_threshold hq hk hre h,
    fun h => detection_above_curve hq hk hre h, hquad,
    stipulated_low_completeness.1,
    (snr_decision_threshold hs ha).1, positive_emission_recovery_iff hs ha⟩

/-! ## Classification fences -/

/-- Equal HI mass and equal surface brightness do not fix
stellar mass: two counterparts at radii 1 and 3 with masses
1 and 9 present identical surface brightness at equal
declared `q` and `k`, while their HI-to-stellar ratios
against the declared HI mass differ by factor 9. Any
classification using the ratio must declare the radius. -/
theorem classification_needs_radius {q k : Rat}
    (hq : q ≠ 0) (hk : k ≠ 0) :
    surfaceBrightness 9 q k 3 = surfaceBrightness 1 q k 1
      ∧ hiToStellar hiMass 1 / hiToStellar hiMass 9 = 9
      ∧ (9 : Rat) ≠ 1 := by
  refine ⟨?_, ?_, by grind⟩
  · unfold surfaceBrightness luminosityOf
    grind
  · unfold hiToStellar hiMass
    grind

/-- A tidal-tail reading and an almost-dark reading are not
separated by any quantity formalized here: the declared
neighbour separations exceed twenty HI radii, which is
arithmetic the paper uses against a tidal origin, while
the same declared inputs leave the stellar mass anywhere
below the threshold curve. Both directions are stated so
neither is oversold. -/
theorem tidal_vs_dark_not_decided :
    20 < neighbourSep2Kpc / hiRadiusKpc
      ∧ completeness gridRe6M5e7I0 gridTrials = 0
      ∧ hiMass / stellarMassLimit = 40
      ∧ beamSeparationArcmin
        < areciboBeamArcmin / 2 + fastBeamArcmin / 2 := by
  refine ⟨neighbour_separation_over_hi_radius.2.1,
    grid_re6_m5e7_fraction, hi_over_stellar_limit, ?_⟩
  unfold beamSeparationArcmin areciboBeamArcmin fastBeamArcmin
  grind

/-! ## Capstone fence -/

/-- Main declaration: capstone fence. Declared ratio 40 at
the declared limit and 10 under radius-doubling weakening;
surface brightness cannot fix mass or radius alone;
completeness collapses with radius on the declared grid;
beam dilution strictly dims; pinpoint scenario shrinks
search area by 324; threshold mass quadruples under radius
doubling. Candidate only, not a confirmed dark galaxy:
every number is conditional on its declared inputs, cited
to Monaci et al. 2026 or stipulated in the model. -/
theorem agc_capstone_fence {q k sb src beam lim re star : Rat}
    (hq : 0 < q) (hk : 0 < k) (_hre : 0 < re)
    (hsb : 0 < sb) (hsrc : 0 < src) (hbeam : 0 < beam)
    (hstar : 0 < star) :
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
      ∧ hiMass / relhicHiCeiling = 2000 / 3 := by
  have hni := sb_nonidentifiability (q := q) (k := k)
    (by grind) (by grind)
  have hquad : thresholdMass lim q k (2 * re)
      = 4 * thresholdMass lim q k re := by
    have h := thresholdMass_radius_scaling (s := 2)
      (lim := lim) (q := q) (k := k) (re := re)
    grind
  exact ⟨fun h => hi_to_stellar_at_least_forty hstar h,
    fun h => hi_to_stellar_weakened_by_radius hstar h,
    hni.2.2.1, hni.2.2.2,
    grid_re2_m5e7_fractions.1, grid_re4_m5e7_fractions.1,
    grid_re6_m5e7_fraction,
    dilutedBrightness_lt hsb hsrc hbeam,
    pinpoint_shrink_vs_fashi_prior (by grind), hquad,
    hi_over_relhic_ceiling.1⟩

/-- Stipulated signed readings, grid fractions, and the square-law
localization comparison under the declared scenario. -/
theorem followup_scenario_comparisons {k : Rat} (hk : k ≠ 0) :
    apertureSnrGRe2 < 1
      ∧ apertureSnrGRe6 < 0
      ∧ completeness gridRe6M1e8I60 gridTrials < 1 / 2
      ∧ completeness gridRe4M5e7I60 gridTrials < 1 / 2
      ∧ searchArea k fashiPriorArcmin
          / searchArea k pinpointScenarioArcmin = 324
      ∧ searchArea k (areciboBeamArcmin / 2)
          / searchArea k pinpointScenarioArcmin = 441 := by
  exact ⟨stipulated_aperture_snr_bounds.1,
    stipulated_aperture_snr_bounds.2.1,
    stipulated_low_completeness.1,
    stipulated_low_completeness.2.2.1,
    pinpoint_shrink_vs_fashi_prior hk,
    pinpoint_shrink_vs_arecibo_radius hk⟩

end

end LeanPool.AgcDarkGalaxy
