/-
Copyright (c) 2026 AgcDarkGalaxy contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcDarkGalaxy.InjectionRecovery

/-!
# Beam dilution, beam geometry, and mass-ratio bounds

Beam dilution in the declared model: a source of area `src`
in a beam of area `beam` has peak surface brightness scaled
by `src / (src + beam)`, a factor in the open unit interval,
increasing in source area, decreasing in beam area, and
exactly one half at equal areas. A compact counterpart and
a diffuse counterpart of equal total flux do not present
equal peaks to a single-dish beam; the two declared beams
(Arecibo 3.5 arcmin, FAST 3 arcmin, centres 2.2 arcmin
apart, Monaci et al. 2026) overlap, and their intersection
is the paper's most probable counterpart location. The
geometry theorems here are exact arithmetic on those
declared widths; no beam pattern is modeled.

Mass ratios, all conditional: at positive stellar mass at
or below the declared limit, HI-to-stellar ratio is at
least 40. Weaken the limit by the radius-doubling factor 4
and the bound falls to 10; the bound is only as strong as
the radius and mass-to-light declarations inside the limit.
A truly starless object has no finite ratio and none is
claimed. Dynamical and RELHIC comparisons are declared-
input arithmetic: HI is `4 / 11` of the declared edge-on
dynamical mass, the stellar limit is `1 / 110` of it, and
the HI mass is `2000 / 3` times the RELHIC ceiling the
paper quotes, which is the arithmetic form of the paper's
statement that this is not a RELHIC.

Candidate only. No ratio here confirms or refutes a dark
galaxy; each is conditional on its declared inputs.
-/

namespace LeanPool.AgcDarkGalaxy

public section

/-! ## Beam dilution factor -/

theorem dilutionFactor_pos {src beam : Rat}
    (hsrc : 0 < src) (hbeam : 0 < beam) :
    0 < dilutionFactor src beam := by
  unfold dilutionFactor
  exact div_pos_of hsrc (by grind)

theorem dilutionFactor_lt_one {src beam : Rat}
    (hsrc : 0 < src) (hbeam : 0 < beam) :
    dilutionFactor src beam < 1 := by
  unfold dilutionFactor
  have h' : src / (src + beam) < (src + beam) / (src + beam) :=
    div_lt_div_of_cross_lt (by grind) (by grind)
      (Rat.mul_lt_mul_of_pos_right (by grind) (by grind))
  grind

theorem dilutionFactor_in_unit {src beam : Rat}
    (hsrc : 0 < src) (hbeam : 0 < beam) :
    InInterval 0 1 (dilutionFactor src beam) := by
  have h1 := dilutionFactor_pos hsrc hbeam
  have h2 := dilutionFactor_lt_one hsrc hbeam
  unfold InInterval
  grind

theorem dilutionFactor_equal_areas {a : Rat} (ha : a ≠ 0) :
    dilutionFactor a a = 1 / 2 := by
  unfold dilutionFactor
  grind

theorem dilutionFactor_scaling {src beam s : Rat}
    (hs : s ≠ 0) (h : src + beam ≠ 0) :
    dilutionFactor (s * src) (s * beam)
      = dilutionFactor src beam := by
  unfold dilutionFactor
  grind

theorem dilutionFactor_mono_src {src src' beam : Rat}
    (hsrc : 0 < src) (hbeam : 0 < beam) (h : src ≤ src') :
    dilutionFactor src beam ≤ dilutionFactor src' beam := by
  unfold dilutionFactor
  apply div_le_div_of_cross (by grind) (by grind)
  have hmul := Rat.mul_le_mul_of_nonneg_right h
    (show (0 : Rat) ≤ beam by grind)
  have he1 : src * (src' + beam) = src * src' + src * beam := by
    grind
  have he2 : src' * (src + beam) = src * src' + src' * beam := by
    grind
  grind

theorem dilutionFactor_anti_beam {src beam beam' : Rat}
    (hsrc : 0 < src) (hbeam : 0 < beam) (h : beam ≤ beam') :
    dilutionFactor src beam' ≤ dilutionFactor src beam := by
  unfold dilutionFactor
  apply div_le_div_of_cross (by grind) (by grind)
  have hmul := Rat.mul_le_mul_of_nonneg_left h
    (show (0 : Rat) ≤ src by grind)
  have he1 : src * (src + beam) = src * src + src * beam := by
    grind
  have he2 : src * (src + beam') = src * src + src * beam' := by
    grind
  grind

theorem dilutionFactor_complement {src beam : Rat}
    (h : src + beam ≠ 0) :
    dilutionFactor src beam + dilutionFactor beam src = 1 := by
  unfold dilutionFactor
  grind

/-- Dilution bounds by area ratio: if the beam is at least
`n` times the source area, the factor is at most
`1 / (1 + n)`; if the source is at least `n` times the
beam, the factor is at least `n / (1 + n)`. -/
theorem dilutionFactor_le_of_beam_ge {src beam n : Rat}
    (hsrc : 0 < src) (hn : 0 ≤ n) (h : n * src ≤ beam) :
    dilutionFactor src beam ≤ 1 / (1 + n) := by
  have hbeam : (0 : Rat) ≤ beam := by
    have hnn := Rat.mul_nonneg hn (show (0 : Rat) ≤ src by grind)
    grind
  unfold dilutionFactor
  apply div_le_div_of_cross (by grind)
    (show (0 : Rat) < 1 + n by grind)
  have he1 : src * (1 + n) = src + n * src := by grind
  grind

theorem dilutionFactor_ge_of_src_ge {src beam n : Rat}
    (hbeam : 0 < beam) (hn : 0 ≤ n) (h : n * beam ≤ src) :
    n / (1 + n) ≤ dilutionFactor src beam := by
  have hsrc : (0 : Rat) ≤ src := by
    have hnn := Rat.mul_nonneg hn (show (0 : Rat) ≤ beam by grind)
    grind
  unfold dilutionFactor
  apply div_le_div_of_cross (show (0 : Rat) < 1 + n by grind)
    (by grind)
  have he1 : n * (src + beam) = n * src + n * beam := by grind
  have he2 : src * (1 + n) = src + n * src := by grind
  grind

theorem dilutedBrightness_lt {sb src beam : Rat}
    (hsb : 0 < sb) (hsrc : 0 < src) (hbeam : 0 < beam) :
    dilutedBrightness sb src beam < sb := by
  unfold dilutedBrightness
  have h1 := dilutionFactor_lt_one hsrc hbeam
  have h2 := dilutionFactor_pos hsrc hbeam
  have h3 := Rat.mul_lt_mul_of_pos_left h1 hsb
  grind

theorem dilutedBrightness_nonneg {sb src beam : Rat}
    (hsb : 0 ≤ sb) (hsrc : 0 < src) (hbeam : 0 < beam) :
    0 ≤ dilutedBrightness sb src beam := by
  unfold dilutedBrightness
  exact Rat.mul_nonneg hsb
    (by have := dilutionFactor_pos hsrc hbeam; grind)

theorem dilutedBrightness_equal_areas {sb a : Rat}
    (ha : a ≠ 0) :
    dilutedBrightness sb a a = sb / 2 := by
  unfold dilutedBrightness
  rw [dilutionFactor_equal_areas ha]
  grind

/-- Main declaration: beam dilution bounds collected. The
factor lies in the unit interval, is one half at equal
areas, is scale-invariant, increases with source area and
decreases with beam area, and strictly dims any positive
peak. Declared dilution model only; no beam pattern is
claimed. -/
theorem beam_dilution_bounds {sb src src' beam beam' : Rat}
    (hsb : 0 < sb) (hsrc : 0 < src) (hbeam : 0 < beam)
    (hsrc' : src ≤ src') (hbeam' : beam ≤ beam') :
    InInterval 0 1 (dilutionFactor src beam)
      ∧ dilutionFactor src src = 1 / 2
      ∧ dilutionFactor (2 * src) (2 * beam)
        = dilutionFactor src beam
      ∧ dilutionFactor src beam ≤ dilutionFactor src' beam
      ∧ dilutionFactor src beam' ≤ dilutionFactor src beam
      ∧ dilutedBrightness sb src beam < sb
      ∧ dilutionFactor src beam + dilutionFactor beam src
        = 1 := by
  exact ⟨dilutionFactor_in_unit hsrc hbeam,
    dilutionFactor_equal_areas (by grind),
    dilutionFactor_scaling (by grind) (by grind),
    dilutionFactor_mono_src hsrc hbeam hsrc',
    dilutionFactor_anti_beam hsrc hbeam hbeam',
    dilutedBrightness_lt hsb hsrc hbeam,
    dilutionFactor_complement (by grind)⟩

/-! ## Declared beam geometry -/

theorem beam_area_ratio {k : Rat} (hk : k ≠ 0) :
    searchArea k areciboBeamArcmin
        / searchArea k fastBeamArcmin = 49 / 36 := by
  unfold searchArea areciboBeamArcmin fastBeamArcmin
  grind

theorem beam_radii :
    areciboBeamArcmin / 2 = 7 / 4
      ∧ fastBeamArcmin / 2 = 3 / 2 := by
  unfold areciboBeamArcmin fastBeamArcmin
  grind

/-- The declared beams overlap and neither contains the
other's centre-to-edge reach trivially: centre separation
2.2 arcmin is below the sum of radii 3.25 arcmin (overlap,
so an intersection lens exists) and above the radius
difference 0.25 arcmin (neither disc contains the other).
Exact arithmetic on declared widths, Monaci et al. 2026;
circular-disc reading of the declared full widths. -/
theorem beam_overlap_declared :
    beamSeparationArcmin
        < areciboBeamArcmin / 2 + fastBeamArcmin / 2
      ∧ areciboBeamArcmin / 2 - fastBeamArcmin / 2
        < beamSeparationArcmin
      ∧ areciboBeamArcmin / 2 + fastBeamArcmin / 2 = 13 / 4
      ∧ beamSeparationArcmin = 11 / 5 := by
  unfold beamSeparationArcmin areciboBeamArcmin fastBeamArcmin
  grind

theorem searchArea_scaling {k r s : Rat} :
    searchArea k (s * r) = s ^ 2 * searchArea k r := by
  unfold searchArea
  grind

theorem searchArea_mono {k r r' : Rat}
    (hk : 0 ≤ k) (hr : 0 ≤ r) (h : r ≤ r') :
    searchArea k r ≤ searchArea k r' := by
  unfold searchArea
  have hsq : r * r ≤ r' * r' := sq_mono hr h
  have h1 := Rat.mul_le_mul_of_nonneg_left hsq hk
  grind

theorem searchArea_ratio {k r r' : Rat}
    (hk : k ≠ 0) (hr' : r' ≠ 0) :
    searchArea k r / searchArea k r' = (r / r') ^ 2 := by
  unfold searchArea
  grind

/-- Main declaration: declared beam geometry. Area ratio
`49 / 36`, overlap without containment, separation below
both full widths. Declared inputs, Monaci et al. 2026. -/
theorem beam_intersection_geometry {k : Rat} (hk : k ≠ 0) :
    searchArea k areciboBeamArcmin
        / searchArea k fastBeamArcmin = 49 / 36
      ∧ beamSeparationArcmin
        < areciboBeamArcmin / 2 + fastBeamArcmin / 2
      ∧ areciboBeamArcmin / 2 - fastBeamArcmin / 2
        < beamSeparationArcmin
      ∧ beamSeparationArcmin < fastBeamArcmin
      ∧ fastBeamArcmin < areciboBeamArcmin := by
  exact ⟨beam_area_ratio hk, beam_overlap_declared.1,
    beam_overlap_declared.2.1, beam_order.2.1, beam_order.1⟩

/-! ## HI-to-stellar lower bounds, conditional -/

theorem hiToStellar_ge_of_le {hi star lim : Rat}
    (hhi : 0 < hi) (hstar : 0 < star) (h : star ≤ lim) :
    hi / lim ≤ hiToStellar hi star := by
  unfold hiToStellar
  apply div_le_div_of_cross (by grind) hstar
  exact Rat.mul_le_mul_of_nonneg_left h (by grind)

theorem hiToStellar_le_of_ge {hi star lim : Rat}
    (hhi : 0 < hi) (hlim : 0 < lim) (h : lim ≤ star) :
    hiToStellar hi star ≤ hi / lim := by
  unfold hiToStellar
  apply div_le_div_of_cross (by grind) hlim
  exact Rat.mul_le_mul_of_nonneg_left h (by grind)

theorem hiToStellar_mono_hi {hi hi' star : Rat}
    (hstar : 0 < star) (h : hi ≤ hi') :
    hiToStellar hi star ≤ hiToStellar hi' star := by
  unfold hiToStellar
  exact div_le_div_of_cross hstar hstar
    (Rat.mul_le_mul_of_nonneg_right h (by grind))

/-- The headline bound, with its conditions visible: at
positive stellar mass at or below the declared limit
`5 * 10 ^ 7`, the HI-to-stellar ratio is at least 40.
Declared inputs, Monaci et al. 2026. The limit inside the
hypothesis carries its radius and mass-to-light
declarations; weaken those and the bound weakens, as the
next theorems quantify. -/
theorem hi_to_stellar_at_least_forty {star : Rat}
    (hstar : 0 < star) (h : star ≤ stellarMassLimit) :
    40 ≤ hiToStellar hiMass star := by
  have h1 := hiToStellar_ge_of_le hiMass_pos hstar h
  rw [hi_over_stellar_limit] at h1
  exact h1

/-- Radius-doubling weakening: if the applicable limit is
four times the declared one, as the threshold scaling gives
when declared radius doubles, the ratio bound falls from
40 to 10. -/
theorem hi_to_stellar_weakened_by_radius {star : Rat}
    (hstar : 0 < star) (h : star ≤ 4 * stellarMassLimit) :
    10 ≤ hiToStellar hiMass star := by
  have h1 := hiToStellar_ge_of_le hiMass_pos hstar h
  have h2 : hiMass / (4 * stellarMassLimit) = 10 := by
    unfold hiMass stellarMassLimit
    grind
  rw [h2] at h1
  exact h1

theorem hi_to_stellar_weakened_by_q {star : Rat}
    (hstar : 0 < star) (h : star ≤ 2 * stellarMassLimit) :
    20 ≤ hiToStellar hiMass star := by
  have h1 := hiToStellar_ge_of_le hiMass_pos hstar h
  have h2 : hiMass / (2 * stellarMassLimit) = 20 := by
    unfold hiMass stellarMassLimit
    grind
  rw [h2] at h1
  exact h1

/-- Combined weakening: radius doubling and `q` doubling
together move the bound from 40 to 5. The declarations
inside the limit are worth a factor 8 in the headline
ratio; that is the identifiability fence in one line. -/
theorem hi_to_stellar_weakened_combined {star : Rat}
    (hstar : 0 < star) (h : star ≤ 8 * stellarMassLimit) :
    5 ≤ hiToStellar hiMass star := by
  have h1 := hiToStellar_ge_of_le hiMass_pos hstar h
  have h2 : hiMass / (8 * stellarMassLimit) = 5 := by
    unfold hiMass stellarMassLimit
    grind
  rw [h2] at h1
  exact h1

/-- Main declaration: HI-to-stellar lower bounds conditional
on declared limits, at the declared limit and under the
radius, mass-to-light, and combined weakenings. Positive
stellar mass is a hypothesis throughout; a starless object
has no finite ratio and none is claimed. -/
theorem hi_to_stellar_lower_bound {star : Rat}
    (hstar : 0 < star) :
    (star ≤ stellarMassLimit → 40 ≤ hiToStellar hiMass star)
      ∧ (star ≤ 2 * stellarMassLimit
        → 20 ≤ hiToStellar hiMass star)
      ∧ (star ≤ 4 * stellarMassLimit
        → 10 ≤ hiToStellar hiMass star)
      ∧ (star ≤ 8 * stellarMassLimit
        → 5 ≤ hiToStellar hiMass star)
      ∧ hiMass / stellarMassLimit = 40 := by
  exact ⟨fun h => hi_to_stellar_at_least_forty hstar h,
    fun h => hi_to_stellar_weakened_by_q hstar h,
    fun h => hi_to_stellar_weakened_by_radius hstar h,
    fun h => hi_to_stellar_weakened_combined hstar h,
    hi_over_stellar_limit⟩

/-! ## Dynamical, H I plus stellar, and RELHIC comparisons -/

theorem hi_over_dynamical :
    hiMass / dynamicalMassEdgeOn = 4 / 11 := by
  unfold hiMass dynamicalMassEdgeOn
  grind

theorem stellar_limit_over_dynamical :
    stellarMassLimit / dynamicalMassEdgeOn = 1 / 110 := by
  unfold stellarMassLimit dynamicalMassEdgeOn
  grind

theorem hi_and_stellar_over_dynamical {star : Rat}
    (_hstar : 0 ≤ star) (h : star ≤ stellarMassLimit) :
    (hiMass + star) / dynamicalMassEdgeOn ≤ 41 / 110 := by
  have h' : star ≤ 5 * 10 ^ 7 := h
  unfold hiMass dynamicalMassEdgeOn
  apply div_le_div_of_cross (by grind) (by grind)
  grind

theorem dynamical_minus_hi :
    dynamicalMassEdgeOn - hiMass = 35 / 10 * 10 ^ 9
      ∧ hiMass < dynamicalMassEdgeOn := by
  unfold dynamicalMassEdgeOn hiMass
  grind

theorem hi_over_relhic_ceiling :
    hiMass / relhicHiCeiling = 2000 / 3
      ∧ 600 < hiMass / relhicHiCeiling := by
  unfold hiMass relhicHiCeiling
  grind

theorem w50_over_relhic :
    w50Alfalfa / relhicW50 = 17 / 4
      ∧ relhicW50 < w50Alfalfa := by
  unfold w50Alfalfa relhicW50
  grind

theorem neighbour_separation_over_hi_radius :
    neighbourSep2Kpc / hiRadiusKpc = 290 / 13
      ∧ 20 < neighbourSep2Kpc / hiRadiusKpc
      ∧ 25 < neighbourSep1Kpc / hiRadiusKpc := by
  unfold neighbourSep2Kpc neighbourSep1Kpc hiRadiusKpc
  grind

/-- Main declaration: dynamical and RELHIC fences as exact
declared-input arithmetic. HI is `4 / 11` of the declared
edge-on dynamical mass, the stellar limit `1 / 110` of it,
H I plus stars at the stellar limit at most `41 / 110` of it, and HI mass
`2000 / 3` times the quoted RELHIC ceiling with line width
`17 / 4` times the quoted RELHIC width. Inclination moves
the dynamical estimate, as the paper notes; edge-on is the
declared case here. -/
theorem dynamical_and_relhic_fences {star : Rat}
    (hstar : 0 ≤ star) (h : star ≤ stellarMassLimit) :
    hiMass / dynamicalMassEdgeOn = 4 / 11
      ∧ stellarMassLimit / dynamicalMassEdgeOn = 1 / 110
      ∧ (hiMass + star) / dynamicalMassEdgeOn ≤ 41 / 110
      ∧ hiMass / relhicHiCeiling = 2000 / 3
      ∧ w50Alfalfa / relhicW50 = 17 / 4
      ∧ hiMass < dynamicalMassEdgeOn := by
  exact ⟨hi_over_dynamical, stellar_limit_over_dynamical,
    hi_and_stellar_over_dynamical hstar h,
    hi_over_relhic_ceiling.1, w50_over_relhic.1,
    dynamical_minus_hi.2⟩

end

end LeanPool.AgcDarkGalaxy
