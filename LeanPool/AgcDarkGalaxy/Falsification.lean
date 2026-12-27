/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcDarkGalaxy.BeamAndMass

/-!
# Follow-up decision thresholds and falsification fences

The follow-up logic, stated as inequalities so it can be
checked rather than asserted.

Position first: search area scales as radius squared. The
declared single-dish position prior is arcminute-scale
(beam radii 1.5 and 1.75 arcmin; the paper notes 94 percent
of FASHI counterparts within 1.5 arcmin). An interferometric
HI pinpoint to a declared scenario radius of 5 arcseconds
shrinks the optical search area by a factor 324 against the
1.5 arcmin prior, and by 441 against the Arecibo beam
radius. The 5 arcsecond figure is a declared scenario, not
a promised VLA performance number; the theorem is the
square law and its evaluation at declared radii. This is
the arithmetic behind the paper's own call for
interferometric HI, for example a VLA rotation map, and
behind ordering that pinpoint before deep optical imaging:
deep optical over the full beam intersection spends the
same exposure over hundreds of times the area a pinpoint
would leave.

Decision thresholds: a counterpart claim at declared mass,
radius, and mass-to-light ratio is a surface-brightness
inequality; a non-detection at a declared limit excludes
exactly the region above the threshold curve and nothing
below it. Completeness below one half at a grid cell means
a non-detection there is the majority outcome even if the
mock is real, so it cannot falsify that cell. Conversely a
detected counterpart above the threshold mass at its
declared radius would break the declared limit statement,
not the arithmetic.

Classification fences: surface brightness, completeness,
and mass ratios together do not decide dark galaxy against
tidal tail against almost-dark galaxy. The decoder
impossibility and the conditional bounds are collected in
the capstone so the numbers cannot be quoted without them.

Candidate only, not confirmed. Nothing here proposes,
schedules, or promises any observation.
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

/-- Main declaration: pinpoint-first arithmetic. Declared
scenario radius 5 arcseconds against declared arcminute
priors shrinks search area by 324 to 441, by the square
law. Scenario and declared inputs only; no observation is
promised or scheduled. -/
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

/-- A declared detection claim is exactly a threshold
inequality: surface brightness at or above the limit iff
mass at or above threshold mass, and a non-detection below
the limit excludes exactly masses at or above threshold at
the declared radius and mass-to-light ratio. Nothing below
the curve is excluded. -/
theorem nondetection_excludes_above_curve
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

/-- The excluded region shrinks as declared radius grows:
a non-detection at radius `2 * re` excludes only masses at
or above four times the radius-`re` threshold, so masses
between the two thresholds are excluded at the smaller
declared radius and not at the larger. Radius declaration
decides what a non-detection means. -/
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

/-- Completeness below one half: at a declared grid cell
with completeness below `1 / 2`, non-recovery is the
majority outcome for that mock, so a non-detection cannot
falsify that cell. Evaluated at the declared radius 6 kpc,
`10 ^ 8` cells and the radius 4 kpc, `5 * 10 ^ 7` cells. -/
theorem low_completeness_cannot_falsify :
    completeness gridRe6M1e8I60 gridTrials < 1 / 2
      ∧ completeness gridRe6M1e8I80 gridTrials < 1 / 2
      ∧ completeness gridRe4M5e7I60 gridTrials < 1 / 2
      ∧ 1 / 2 < completeness gridRe2M5e7I0 gridTrials
      ∧ 1 - completeness gridRe6M1e8I60 gridTrials = 3 / 5 := by
  unfold completeness gridRe6M1e8I60 gridRe6M1e8I80
    gridRe4M5e7I60 gridRe2M5e7I0 gridTrials
  grind

/-- Signal-to-noise decision threshold in squared form at
the declared recovery cut 5: recovery requires flux squared
at least 25 times noise squared, and the declared aperture
readings at the beam intersection, both below 1, are far
below that cut. Declared inputs and squared model. -/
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

/-- Main declaration: falsification thresholds. A
non-detection excludes exactly the region above the
threshold curve at declared radius and mass-to-light ratio;
the excluded threshold quadruples under radius doubling;
declared low-completeness cells cannot be falsified by a
non-detection; the recovery cut is flux squared at least
25 times noise squared. -/
theorem falsification_thresholds {lim m q k re flux sigmaPix area : Rat}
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
        ↔ 25 * noiseSq sigmaPix area ≤ flux ^ 2) := by
  have hquad : thresholdMass lim q k (2 * re)
      = 4 * thresholdMass lim q k re := by
    have h := thresholdMass_radius_scaling (s := 2)
      (lim := lim) (q := q) (k := k) (re := re)
    grind
  exact ⟨fun h => nondetection_excludes_above_curve hq hk hre h,
    fun h => detection_above_curve hq hk hre h, hquad,
    low_completeness_cannot_falsify.1,
    (snr_decision_threshold hs ha).1⟩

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
to Monaci et al. 2026 or to the 2026-12-26 archival grid. -/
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

/-- Main declaration: follow-up ordering, as inequalities.
The declared aperture readings show no excess, declared
low-completeness cells cannot be falsified by that
non-excess, and a pinpoint scenario shrinks the search
area by 324 before deep optical imaging is spent over it.
That ordering, position before depth, is the strongest
follow-up statement the declared inputs support. -/
theorem followup_decision_order {k : Rat} (hk : k ≠ 0) :
    apertureSnrGRe2 < 1
      ∧ apertureSnrGRe6 < 0
      ∧ completeness gridRe6M1e8I60 gridTrials < 1 / 2
      ∧ completeness gridRe4M5e7I60 gridTrials < 1 / 2
      ∧ searchArea k fashiPriorArcmin
          / searchArea k pinpointScenarioArcmin = 324
      ∧ searchArea k (areciboBeamArcmin / 2)
          / searchArea k pinpointScenarioArcmin = 441 := by
  exact ⟨aperture_no_excess_declared.1,
    aperture_no_excess_declared.2.1,
    low_completeness_cannot_falsify.1,
    low_completeness_cannot_falsify.2.2.1,
    pinpoint_shrink_vs_fashi_prior hk,
    pinpoint_shrink_vs_arecibo_radius hk⟩

end

end LeanPool.AgcDarkGalaxy
