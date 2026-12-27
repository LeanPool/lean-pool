/-
Copyright (c) 2026 AgcDarkGalaxy contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# AGC 322753: declared inputs and rational toolkit

Monaci, Forbes, Couch, and Brodie (2026), DOI 10.1093/mnras/stag1874,
supply the rounded astronomical constants and the published mock-visibility
settings. The December 26 aperture readings and recovery counts used in the
Lean model are stipulated inputs.

At mass-to-light ratio q, m / q gives total luminosity. Mean surface brightness
inside the half-light radius uses half that luminosity. The model absorbs the
factor of two into k, so k is twice the geometric aperture coefficient.
For example, the circular-aperture convention corresponds to twice pi.
The exact rational results concern this scaling law, squared aperture noise
and signal-to-noise, and recovered-over-trials fractions on stipulated grids.
-/

namespace LeanPool.AgcDarkGalaxy

public section

/-! ## Declared observational inputs (Monaci et al. 2026) -/

/-- Adopted HI mass, about `2 * 10 ^ 9` solar masses.
Declared input: Monaci et al. 2026, DOI 10.1093/mnras/stag1874
(ALFALFA `log M_HI = 9.39`, FASHI `log M_HI = 9.16`, adopted
value about `2e9 Msun`). Rounded; used only as declared. -/
@[expose] def hiMass : Rat := 2 * 10 ^ 9

/-- Stellar-mass upper limit `5 * 10 ^ 7` solar masses from
the paper's injection tests at declared effective radius and
mass-to-light ratio. Declared, model-dependent input:
Monaci et al. 2026. Not a radius-independent bound; proving
exactly that dependence is the point of this project. -/
@[expose] def stellarMassLimit : Rat := 5 * 10 ^ 7

/-- Assumed mean distance 95 Mpc, about 310 million
light-years. Declared input: Monaci et al. 2026. -/
@[expose] def distanceMpc : Rat := 95

/-- ALFALFA (Arecibo) beam full width 3.5 arcmin.
Declared input: Monaci et al. 2026. -/
@[expose] def areciboBeamArcmin : Rat := 7 / 2

/-- FASHI (FAST) beam full width 3 arcmin.
Declared input: Monaci et al. 2026. -/
@[expose] def fastBeamArcmin : Rat := 3

/-- Separation of the two beam centres, 2.2 arcmin. The beam
intersection is the paper's most probable counterpart
location. Declared input: Monaci et al. 2026. -/
@[expose] def beamSeparationArcmin : Rat := 22 / 10

/-- ALFALFA line width `W50 = 85` km/s (plus or minus 9).
Declared input: Monaci et al. 2026. -/
@[expose] def w50Alfalfa : Rat := 85

/-- FASHI line width `W50 = 84.93` km/s (plus or minus 2.24).
Declared input: Monaci et al. 2026. -/
@[expose] def w50Fashi : Rat := 8493 / 100

/-- ALFALFA recession velocity `cz = 6963` km/s (plus or
minus 5). Declared input: Monaci et al. 2026. -/
@[expose] def czAlfalfa : Rat := 6963

/-- FASHI recession velocity `cz = 6967.19` km/s (plus or
minus 1.12). Declared input: Monaci et al. 2026. -/
@[expose] def czFashi : Rat := 696719 / 100

/-- Edge-on dynamical mass estimate about `5.5 * 10 ^ 9`
solar masses. Declared input: Monaci et al. 2026. -/
@[expose] def dynamicalMassEdgeOn : Rat := 55 / 10 * 10 ^ 9

/-- HI radius about 13 kpc from the size relation.
Declared input: Monaci et al. 2026. -/
@[expose] def hiRadiusKpc : Rat := 13

/-- No optical counterpart to about 27.5 mag per square
arcsecond in DESI Legacy Imaging Surveys. Declared input:
Monaci et al. 2026. Carried as a record only; magnitudes are
not formalized in this project. -/
@[expose] def legacySurfaceBrightnessLimitMag : Rat := 55 / 2

/-- RELHIC comparison ceiling `M_HI <= 3 * 10 ^ 6` solar
masses quoted in the paper's discussion. Declared input:
Monaci et al. 2026. -/
@[expose] def relhicHiCeiling : Rat := 3 * 10 ^ 6

/-- RELHIC comparison line width `W50` about 20 km/s quoted
in the paper's discussion. Declared input: Monaci et al.
2026. -/
@[expose] def relhicW50 : Rat := 20

/-- Nearest luminous neighbour UGC 12179 projected
separation 330 kpc. Declared input: Monaci et al. 2026. -/
@[expose] def neighbourSep1Kpc : Rat := 330

/-- Nearest luminous neighbour PGC 069656 projected
separation 290 kpc. Declared input: Monaci et al. 2026. -/
@[expose] def neighbourSep2Kpc : Rat := 290

/-! ## Declared injection-grid inputs -/

/-- Paper injection grid: 25 mock galaxies, effective radius
2 to 6 kpc, stellar mass `10 ^ 7` to `10 ^ 8`, `M/Lg` 0.5 and
1, Sersic index 1, inclination 60 degrees. A `5 * 10 ^ 7`
solar-mass counterpart is visible to effective radius 5 kpc
at `M/Lg = 0.5` and to 4 kpc at `M/Lg = 1`.
Declared inputs: Monaci et al. 2026. -/
@[expose] def paperVisibleRadiusHalf : Rat := 5

/-- Paper injection visibility radius at `M/Lg = 1`, 4 kpc.
Declared input: Monaci et al. 2026. -/
@[expose] def paperVisibleRadiusOne : Rat := 4

/-- Stipulated aperture-recovery grid with Legacy DR10 g-band settings:
exponential disc, mass-to-light ratio 0.5 and 60 trials per cell.
At mass 5 * 10 ^ 7 solar masses, effective radius 2 kpc, and face-on inclination,
the stipulated recovered count is 50. -/
@[expose] def gridRe2M5e7I0 : Rat := 50

/-- Stipulated recovered count, `5 * 10 ^ 7`, radius
2 kpc, inclination 60 degrees: 60 of 60. Stipulated model input. -/
@[expose] def gridRe2M5e7I60 : Rat := 60

/-- Stipulated recovered count, `5 * 10 ^ 7`, radius
2 kpc, inclination 80 degrees: 60 of 60. Stipulated model input. -/
@[expose] def gridRe2M5e7I80 : Rat := 60

/-- Stipulated recovered count, `5 * 10 ^ 7`, radius
4 kpc, face-on: 1 of 60. Stipulated model input. -/
@[expose] def gridRe4M5e7I0 : Rat := 1

/-- Stipulated recovered count, `5 * 10 ^ 7`, radius
4 kpc, inclination 60 degrees: 4 of 60. Stipulated model input. -/
@[expose] def gridRe4M5e7I60 : Rat := 4

/-- Stipulated recovered count, `5 * 10 ^ 7`, radius
4 kpc, inclination 80 degrees: 1 of 60. Stipulated model input. -/
@[expose] def gridRe4M5e7I80 : Rat := 1

/-- Stipulated recovered count, `5 * 10 ^ 7`, radius
6 kpc, face-on: 0 of 60. Stipulated model input. -/
@[expose] def gridRe6M5e7I0 : Rat := 0

/-- Stipulated recovered count, `10 ^ 8`, radius 4 kpc,
face-on: 50 of 60. Stipulated model input. -/
@[expose] def gridRe4M1e8I0 : Rat := 50

/-- Stipulated recovered count, `10 ^ 8`, radius 4 kpc,
inclination 60 degrees: 51 of 60. Stipulated model input. -/
@[expose] def gridRe4M1e8I60 : Rat := 51

/-- Stipulated recovered count, `10 ^ 8`, radius 4 kpc,
inclination 80 degrees: 58 of 60. Stipulated model input. -/
@[expose] def gridRe4M1e8I80 : Rat := 58

/-- Stipulated recovered count, `10 ^ 8`, radius 6 kpc,
face-on: 23 of 60. Stipulated model input. -/
@[expose] def gridRe6M1e8I0 : Rat := 23

/-- Stipulated recovered count, `10 ^ 8`, radius 6 kpc,
inclination 60 degrees: 24 of 60. Stipulated model input. -/
@[expose] def gridRe6M1e8I60 : Rat := 24

/-- Stipulated recovered count, `10 ^ 8`, radius 6 kpc,
inclination 80 degrees: 18 of 60. Stipulated model input. -/
@[expose] def gridRe6M1e8I80 : Rat := 18

/-- Stipulated recovered count, `3 * 10 ^ 7`, radius
2 kpc, face-on: 9 of 60 (15 percent). Stipulated model input. -/
@[expose] def gridRe2M3e7I0 : Rat := 9

/-- Trials per stipulated grid cell, 60. Stipulated model input. -/
@[expose] def gridTrials : Rat := 60

/-- Stipulated g-band aperture signal-to-noise at radius 2 kpc, rounded to 0.07. -/
@[expose] def apertureSnrGRe2 : Rat := 7 / 100

/-- Stipulated g-band aperture signal-to-noise at radius 6 kpc, rounded to -1.07. -/
@[expose] def apertureSnrGRe6 : Rat := -107 / 100

/-! ## Model definitions -/

/-- Closed interval membership, endpoints included. -/
@[expose] def InInterval (lo hi x : Rat) : Prop :=
  lo ≤ x ∧ x ≤ hi

/-- Luminosity at declared mass-to-light ratio `q`:
`m / q`. Units are whatever consistent system the caller
declares; the algebra is unit-free. -/
@[expose] def luminosityOf (m q : Rat) : Rat := m / q

/-- Mean brightness inside effective radius re, where k is twice the
geometric coefficient of the aperture area. This gives half the total
luminosity divided by the aperture area. -/
@[expose] def surfaceBrightness (m q k re : Rat) : Rat :=
  luminosityOf m q / (k * re ^ 2)

/-- Threshold stellar mass whose mean surface brightness is
exactly a declared limit `lim`: `lim * q * k * re ^ 2`.
Inverse of `surfaceBrightness` in the mass argument. -/
@[expose] def thresholdMass (lim q k re : Rat) : Rat :=
  lim * q * k * re ^ 2

/-- Projected-area factor form: inclination or projection
compresses the apparent area by a declared factor `a`, so
surface brightness divides by `a`. Face-on is `a = 1`;
edge-on discs have small `a`. The factor is declared, never
derived from an inclination angle here. -/
@[expose] def surfaceBrightnessProj (m q k re a : Rat) : Rat :=
  surfaceBrightness m q k re / a

/-- Aperture noise squared: per-pixel noise `sigmaPix`
squared times aperture area in pixels. Carried squared so
no square root is evaluated. -/
@[expose] def noiseSq (sigmaPix area : Rat) : Rat :=
  sigmaPix ^ 2 * area

/-- Squared signal-to-noise magnitude, independent of the sign of flux. -/
@[expose] def snrSq (flux sigmaPix area : Rat) : Rat :=
  flux ^ 2 / noiseSq sigmaPix area

/-- Injection-recovery completeness: recovered over trials. -/
@[expose] def completeness (recovered trials : Rat) : Rat :=
  recovered / trials

/-- Beam dilution factor for a source of area `src` observed
with a beam of area `beam`: `src / (src + beam)`. Peak
surface brightness is multiplied by this factor in the
declared dilution model. -/
@[expose] def dilutionFactor (src beam : Rat) : Rat :=
  src / (src + beam)

/-- Diluted peak surface brightness in the declared model. -/
@[expose] def dilutedBrightness (sb src beam : Rat) : Rat :=
  sb * dilutionFactor src beam

/-- Search area proxy at abstract shape constant `k` and
radius `r`: `k * r ^ 2`. Only ratios are ever used. -/
@[expose] def searchArea (k r : Rat) : Rat := k * r ^ 2

/-- HI-to-stellar mass ratio. Meaningful only for positive
stellar mass; every theorem using it carries that hypothesis
explicitly, because a truly starless object has no finite
ratio and this project does not claim one. -/
@[expose] def hiToStellar (hi star : Rat) : Rat := hi / star

/-! ## Division order toolkit (core has only strict forms) -/

theorem div_nonneg_of {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  by_cases h : 0 ≤ a / b
  · exact h
  · exfalso
    have hlt : a / b < 0 := by grind
    rw [Rat.div_lt_iff hb] at hlt
    grind

theorem div_pos_of {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

/-- Cross-multiplication criterion for division order at
positive denominators: the workhorse for every threshold and
completeness transport in this project. -/
theorem div_le_div_of_cross {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x * v ≤ u * y) :
    x / y ≤ u / v := by
  have hdiff : u / v - x / y = (u * y - x * v) / (v * y) := by
    grind
  have hnn : 0 ≤ (u * y - x * v) / (v * y) :=
    div_nonneg_of (by grind) (Rat.mul_pos hv hy)
  grind

theorem div_lt_div_of_cross_lt {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x * v < u * y) :
    x / y < u / v := by
  have hdiff : u / v - x / y = (u * y - x * v) / (v * y) := by
    grind
  have hpos : 0 < (u * y - x * v) / (v * y) :=
    div_pos_of (by grind) (Rat.mul_pos hv hy)
  grind

theorem cross_le_of_div_le {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x / y ≤ u / v) :
    x * v ≤ u * y := by
  by_cases hc : x * v ≤ u * y
  · exact hc
  · exfalso
    have hlt : u / v - x / y < 0 := by
      have hdiff : u / v - x / y = (u * y - x * v) / (v * y) := by
        grind
      rw [hdiff, Rat.div_lt_iff (Rat.mul_pos hv hy)]
      grind
    grind

theorem cross_lt_of_div_lt {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x / y < u / v) :
    x * v < u * y := by
  by_cases hc : x * v < u * y
  · exact hc
  · exfalso
    have hle : u / v ≤ x / y :=
      div_le_div_of_cross hv hy (by grind)
    grind

theorem div_le_div_iff_pos {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) :
    x / y ≤ u / v ↔ x * v ≤ u * y :=
  ⟨cross_le_of_div_le hy hv, div_le_div_of_cross hy hv⟩

theorem div_lt_div_iff_pos {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) :
    x / y < u / v ↔ x * v < u * y :=
  ⟨cross_lt_of_div_lt hy hv, div_lt_div_of_cross_lt hy hv⟩

/-- A fraction with numerator between zero and denominator
lies in the unit interval: the completeness bound. -/
theorem fraction_in_unit {a b : Rat}
    (ha : 0 ≤ a) (hb : 0 < b) (h : a ≤ b) :
    InInterval 0 1 (a / b) := by
  constructor
  · exact div_nonneg_of ha hb
  · have h' : a / b ≤ b / b :=
      div_le_div_of_cross hb hb
        (Rat.mul_le_mul_of_nonneg_right h (by grind))
    grind

/-! ## Square toolkit -/

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have h3 := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos_of_ne {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  have h1 := sq_nonneg x
  have h2 : x * x ≠ 0 := by grind
  grind

theorem sq_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h ha
  have h3 := Rat.mul_le_mul_of_nonneg_left h (by grind : 0 ≤ b)
  grind

theorem sq_strictMono {a b : Rat} (ha : 0 ≤ a) (h : a < b) :
    a * a < b * b := by
  have h1 : a * a ≤ a * b :=
    Rat.mul_le_mul_of_nonneg_left (by grind) ha
  have h2 : a * b < b * b := by
    by_cases hb : a = 0
    · subst hb
      have hpos : 0 < b * b := sq_pos_of_ne (by grind)
      grind
    · exact Rat.mul_lt_mul_of_pos_right h (by grind)
  grind

theorem sq_le_of_abs_le {a b : Rat}
    (h1 : -b ≤ a) (h2 : a ≤ b) (_hb : 0 ≤ b) :
    a * a ≤ b * b := by
  by_cases ha : 0 ≤ a
  · exact sq_mono ha h2
  · have h3 : -a ≤ b := by grind
    have h4 := sq_mono (by grind : (0 : Rat) ≤ -a) h3
    grind

/-- Bernoulli variance factor bound: `p * (1 - p) ≤ 1 / 4`
for every rational `p`, with equality at `p = 1 / 2`. This
is the abstract core of the completeness error bound; no
sampling model is asserted by this lemma alone. -/
theorem variance_factor_le_quarter (p : Rat) :
    p * (1 - p) ≤ 1 / 4 := by
  have h : 0 ≤ (p - 1 / 2) * (p - 1 / 2) := sq_nonneg _
  grind

theorem variance_factor_eq_quarter :
    (1 / 2 : Rat) * (1 - 1 / 2) = 1 / 4 := by grind

theorem variance_factor_nonneg {p : Rat}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ p * (1 - p) :=
  Rat.mul_nonneg h0 (by grind)

/-! ## Declared-input arithmetic -/

theorem hiMass_pos : 0 < hiMass := by unfold hiMass; grind

theorem stellarMassLimit_pos : 0 < stellarMassLimit := by
  unfold stellarMassLimit; grind

theorem distanceMpc_pos : 0 < distanceMpc := by
  unfold distanceMpc; grind

theorem beams_pos :
    0 < areciboBeamArcmin ∧ 0 < fastBeamArcmin
      ∧ 0 < beamSeparationArcmin := by
  unfold areciboBeamArcmin fastBeamArcmin beamSeparationArcmin
  grind

/-- The headline declared ratio: adopted HI mass over the
declared stellar-mass limit is exactly 40. This is
arithmetic on declared inputs, conditional on the limit's
declared radius and mass-to-light assumptions. -/
theorem hi_over_stellar_limit :
    hiMass / stellarMassLimit = 40 := by
  unfold hiMass stellarMassLimit
  grind

theorem cz_agreement :
    czFashi - czAlfalfa = 419 / 100
      ∧ czAlfalfa < czFashi
      ∧ czFashi - czAlfalfa < 5 := by
  unfold czFashi czAlfalfa
  grind

theorem w50_agreement :
    w50Alfalfa - w50Fashi = 7 / 100
      ∧ w50Fashi < w50Alfalfa
      ∧ w50Alfalfa - w50Fashi < 1 := by
  unfold w50Alfalfa w50Fashi
  grind

theorem beam_order :
    fastBeamArcmin < areciboBeamArcmin
      ∧ beamSeparationArcmin < fastBeamArcmin
      ∧ areciboBeamArcmin - fastBeamArcmin = 1 / 2 := by
  unfold fastBeamArcmin areciboBeamArcmin beamSeparationArcmin
  grind

/-- Main declaration: the declared inputs are mutually
consistent as transcribed, and the two independent HI
detections agree in velocity and line width to well inside
the declared ALFALFA uncertainties. Consistency of declared
inputs only; no detection, counterpart, or classification
is proved. -/
theorem declared_inputs_consistent :
    hiMass / stellarMassLimit = 40
      ∧ 0 < stellarMassLimit ∧ stellarMassLimit < hiMass
      ∧ czFashi - czAlfalfa = 419 / 100
      ∧ czFashi - czAlfalfa < 5
      ∧ w50Alfalfa - w50Fashi = 7 / 100
      ∧ beamSeparationArcmin < fastBeamArcmin
      ∧ fastBeamArcmin < areciboBeamArcmin
      ∧ distanceMpc = 95
      ∧ hiRadiusKpc = 13
      ∧ neighbourSep2Kpc < neighbourSep1Kpc := by
  unfold hiMass stellarMassLimit czFashi czAlfalfa
    w50Alfalfa w50Fashi beamSeparationArcmin fastBeamArcmin
    areciboBeamArcmin distanceMpc hiRadiusKpc
    neighbourSep2Kpc neighbourSep1Kpc
  grind

end

end LeanPool.AgcDarkGalaxy
