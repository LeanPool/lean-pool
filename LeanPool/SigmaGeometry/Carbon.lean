/-
Copyright (c) 2026 SigmaGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SigmaGeometry.Healing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Rat
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Conditional carbon spacing and signed reflection

The real cube root of the stipulated one-carbon-per-cell volume gives the
candidate spacing. The signed reflection amplitude is a linear fractional
function of the impedance ratio. The separate affine-width calculation
identifies the coefficients of a fit to two prescribed data pairs.
-/

namespace LeanPool.SigmaGeometry

public section

/-- Sharp-boundary reflection amplitude at impedance ratio `z`. -/
@[expose] def rSharp (z : Rat) : Rat := (z - 1) / (z + 1)

/-- Three percent reflection exactly at `z = 103 / 97`. -/
theorem carbon_r003_z : rSharp (103 / 97) = 3 / 100 := by
  unfold rSharp; grind

/-- The signed amplitude +3/100 corresponds to impedance ratio 103/97.
At the pole z = -1 the totalized rational value is zero. -/
theorem rSharp_signed_eq_3pct_iff {z : Rat} :
    rSharp z = 3 / 100 ↔ z = 103 / 97 := by
  by_cases hz : z = -1
  · subst hz
    norm_num [rSharp]
  · constructor
    · intro h
      have inverse := TauCeti.moebius_inv_moebius
        (a := (1 : Rat)) (b := -1) (c := 1) (d := 1) (t := z)
        (by norm_num) (by simp only [one_mul]; grind)
      have hForm : (1 * z + (-1)) / (1 * z + 1) = rSharp z := by
        simp only [rSharp, one_mul, sub_eq_add_neg]
      rw [hForm, h] at inverse
      norm_num at inverse
      exact inverse.symm
    · rintro rfl
      exact carbon_r003_z

theorem z_of_rSharp_3pct {z : Rat} (_hz : 0 < z)
    (h : rSharp z = 3 / 100) : z = 103 / 97 :=
  rSharp_signed_eq_3pct_iff.mp h

theorem rSharp_eq_3pct_iff {z : Rat} (_hz : 0 < z) :
    rSharp z = 3 / 100 ↔ z = 103 / 97 :=
  rSharp_signed_eq_3pct_iff

/-- Signed reflection sign, for `z > -1` so the denominator
`z + 1` is positive: reflection is positive exactly above matched
impedance `z = 1`, negative exactly below it, and zero exactly at
it. The sign is physical: it records which side has the larger
impedance. -/
theorem rSharp_sign {z : Rat} (hz : -1 < z) :
    (0 < rSharp z ↔ 1 < z)
      ∧ (rSharp z < 0 ↔ z < 1)
      ∧ (rSharp z = 0 ↔ z = 1) := by
  have hden : (0 : Rat) < z + 1 := by grind
  unfold rSharp
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      by_cases hle : z ≤ 1
      · exfalso
        have hnonpos : (z - 1) / (z + 1) ≤ 0 :=
          div_le_of_le_mul hden (by grind)
        grind
      · grind
    · intro h
      exact lt_div_of_mul_lt hden (by grind)
  · constructor
    · intro h
      by_cases hle : 1 ≤ z
      · exfalso
        have hnonneg : (0 : Rat) ≤ (z - 1) / (z + 1) :=
          le_div_of_mul_le hden (by grind)
        grind
      · grind
    · intro h
      exact div_lt_of_lt_mul hden (by grind)
  · constructor
    · intro h
      have hc : z - 1 = 0 * (z + 1) :=
        (div_eq_iff_mul_eq (by grind)).mp h
      grind
    · intro h
      rw [h]
      grind

/-- General inversion: `R` determines `z = (1 + R) / (1 - R)`
uniquely for `R ≠ 1`, and every such `R` comes from that `z`. -/
theorem z_of_rSharp {z R : Rat} (hz : z + 1 ≠ 0)
    (h : rSharp z = R) : z * (1 - R) = 1 + R := by
  unfold rSharp at h
  have hc : z - 1 = R * (z + 1) := (div_eq_iff_mul_eq hz).mp h
  grind

theorem rSharp_of_z_eq {z R : Rat} (hz : z + 1 ≠ 0)
    (h : z * (1 - R) = 1 + R) : rSharp z = R := by
  unfold rSharp
  apply (div_eq_iff_mul_eq hz).mpr
  grind

/-- Reflection is strictly monotone in impedance ratio on positive
`z`: larger contrast, larger reflection, no plateau where a range
of outside media gives the same `R`. -/
theorem rSharp_strictMono {z₁ z₂ : Rat}
    (h1 : 0 < z₁) (h : z₁ < z₂) :
    rSharp z₁ < rSharp z₂ := by
  unfold rSharp
  apply div_lt_div_of_cross (by grind) (by grind)
  have key : (2 : Rat) * z₁ < 2 * z₂ :=
    Rat.mul_lt_mul_of_pos_left h (by grind)
  grind

theorem rSharp_eq_one_imp_near {z : Rat} (hz : 0 < z)
    (h : rSharp z = 0) : z = 1 := by
  unfold rSharp at h
  have hc : z - 1 = 0 * (z + 1) :=
    (div_eq_iff_mul_eq (by grind)).mp h
  grind

theorem rSharp_one : rSharp 1 = 0 := by unfold rSharp; grind

theorem z_3pct_near_one :
    (1 : Rat) < 103 / 97 ∧ (103 / 97 : Rat) < 107 / 100 := by
  constructor <;> grind

theorem z_3pct_sq_lt : (103 / 97 : Rat) * (103 / 97) < 113 / 100 := by
  grind

/-- Reflection below three percent exactly when impedance ratio is
below `103 / 97`, for positive `z`: the threshold is crossed once. -/
theorem rSharp_lt_3pct_iff {z : Rat} (hz : 0 < z) :
    rSharp z < 3 / 100 ↔ z < 103 / 97 := by
  constructor
  · intro h
    by_cases hzz : z < 103 / 97
    · exact hzz
    · exfalso
      by_cases heq : z = 103 / 97
      · rw [heq, carbon_r003_z] at h
        grind
      · have hgt := rSharp_strictMono (by grind : (0 : Rat) < 103 / 97)
          (by grind : 103 / 97 < z)
        rw [carbon_r003_z] at hgt
        grind
  · intro h
    have hlt := rSharp_strictMono hz h
    rwa [carbon_r003_z] at hlt

/-! ## Cube-law spacing

One carbon mass per cell at the stated density gives a cell volume
ratio near `2.0975`, whose cube root is the candidate spacing.
Cube bounds pin the spacing; cube monotonicity makes it unique. -/

theorem cube_strictMono_nonneg {a b : Rat} (ha : 0 ≤ a) (h : a < b) :
    a * a * a < b * b * b := by
  have hfact : b * b * b - a * a * a
      = (b - a) * (b * b + b * a + a * a) := by grind
  have hpos : (0 : Rat) < b * b + b * a + a * a := by
    have hb : (0 : Rat) < b := by grind
    have h1 := Rat.mul_pos hb hb
    have h2 := Rat.mul_nonneg (Rat.le_of_lt hb) ha
    have h3 := Rat.mul_nonneg ha ha
    grind
  have hprod := Rat.mul_pos (show (0 : Rat) < b - a by grind) hpos
  grind

theorem cube_unique_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a * a = b * b * b) : a = b := by
  by_cases hab : a = b
  · exact hab
  · exfalso
    by_cases hlt : a < b
    · have := cube_strictMono_nonneg ha hlt
      grind
    · have := cube_strictMono_nonneg hb (by grind : b < a)
      grind

/-- Spacing bounds from the stated volume ratio `2.0975`:
`1.28^3 < 2.0975 < 1.29^3`, in exact integer form. -/
theorem carbon_spacing_cube_bounds :
    (128 : Int) ^ 3 * 10000 < 20975 * 100 ^ 3
      ∧ 20975 * 100 ^ 3 < (129 : Int) ^ 3 * 10000 := by
  decide

theorem carbon_spacing_bounds_rat :
    (128 / 100 : Rat) * (128 / 100) * (128 / 100) < 20975 / 10000
      ∧ (20975 / 10000 : Rat)
        < (129 / 100) * (129 / 100) * (129 / 100) := by
  constructor <;> grind

/-- Candidate carbon spacing as a real cube root:
`(20975 / 10000) ^ (1 / 3 : ℝ)`, conditional on the
one-carbon-per-cell reading. -/
@[expose] noncomputable def carbonSpacingReal : ℝ :=
  (20975 / 10000 : ℝ) ^ ((1 : ℝ) / 3)

theorem carbonSpacingReal_cube :
    carbonSpacingReal ^ 3 = 20975 / 10000 := by
  unfold carbonSpacingReal
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hexp : (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 := by norm_num
  rw [hexp, Real.rpow_one]

theorem carbonSpacingReal_nonneg : 0 ≤ carbonSpacingReal := by
  unfold carbonSpacingReal
  exact Real.rpow_nonneg (by norm_num) _

theorem carbonSpacingReal_pos : 0 < carbonSpacingReal := by
  have hnn := carbonSpacingReal_nonneg
  by_cases h0 : carbonSpacingReal = 0
  · exfalso
    have hc := carbonSpacingReal_cube
    rw [h0] at hc
    norm_num at hc
  · exact lt_of_le_of_ne hnn (fun h => h0 h.symm)

theorem carbon_spacing_bounds_of_cube_eq {a : ℝ} (ha : 0 ≤ a)
    (h : a ^ 3 = 20975 / 10000) :
    128 / 100 < a ∧ a < 129 / 100 := by
  constructor
  · have hLower : (0 : ℝ) ≤ 128 / 100 := by positivity
    apply (pow_lt_pow_iff_left₀ hLower ha (by decide : (3 : ℕ) ≠ 0)).mp
    rw [h]
    norm_num
  · have hUpper : (0 : ℝ) ≤ 129 / 100 := by positivity
    apply (pow_lt_pow_iff_left₀ ha hUpper (by decide : (3 : ℕ) ≠ 0)).mp
    rw [h]
    norm_num

theorem carbonSpacingReal_bounds :
    128 / 100 < carbonSpacingReal ∧ carbonSpacingReal < 129 / 100 :=
  carbon_spacing_bounds_of_cube_eq carbonSpacingReal_nonneg carbonSpacingReal_cube

/-- Cube-root enclosure for the stipulated one-carbon-per-cell volume. -/
theorem carbon_spacing_cbrt_bounds :
    128 / 100 < (20975 / 10000 : ℝ) ^ ((1 : ℝ) / 3)
      ∧ (20975 / 10000 : ℝ) ^ ((1 : ℝ) / 3) < 129 / 100 :=
  carbonSpacingReal_bounds

/-- Model spacing at the stipulated one-carbon-per-cell volume. -/
noncomputable abbrev carbonSpacing : ℝ := carbonSpacingReal

theorem carbon_spacing_cube : carbonSpacing ^ 3 = 20975 / 10000 :=
  carbonSpacingReal_cube

theorem carbon_spacing_bounds : 128 / 100 < carbonSpacing ∧ carbonSpacing < 129 / 100 :=
  carbonSpacingReal_bounds

/-- Cube-law replication: doubling radius at fixed density
multiplies volume, hence atom count and mass, by eight. -/
theorem replication_cube (r : Rat) :
    (2 * r) * (2 * r) * (2 * r) = 8 * (r * r * r) := by grind

theorem girth_doubles (c r : Rat) : c * (2 * r) = 2 * (c * r) := by
  grind

/-- Composition degeneracy: at the same volume, mass ratio is
exactly density ratio. Girth alone cannot fix mass; the carbon
anchor is a declared density, not a derivation of composition. -/
theorem mass_ratio_eq_density_ratio {v d1 d2 : Rat}
    (hv : v ≠ 0) (hd : d2 ≠ 0) :
    (d1 * v) / (d2 * v) = d1 / d2 := by grind

theorem carbon_density_spread : (7 / 4 : Rat) < 3510 / 2000 := by
  grind

/-! ## Conditional width and sigma-if-width

If both the candidate healing length and the carbon spacing are
supplied, the healing width is their product and inherits interval
bounds. Neither input is derived here; this is the arithmetic a
future scale measurement would test. -/

theorem carbon_healing_width_bounds_real :
    (5619 / 10000) * (128 / 100)
        < xiCandidateReal * carbonSpacingReal
      ∧ xiCandidateReal * carbonSpacingReal
        < (5620 / 10000) * (129 / 100) := by
  obtain ⟨hxi1, hxi2⟩ := xiCandidateReal_bounds
  obtain ⟨ha1, ha2⟩ := carbonSpacingReal_bounds
  exact healing_width_bounds_real hxi1 hxi2 ha1 ha2

theorem carbon_width_below_spacing_real :
    xiCandidateReal * carbonSpacingReal < carbonSpacingReal := by
  have hb := xiCandidateReal_bounds.2
  have hlt : xiCandidateReal < 1 := by
    have hgap : (5620 / 10000 : ℝ) < 1 := by norm_num
    linarith
  exact healing_width_lt_spacing_real hlt carbonSpacingReal_pos

/-- Attenuation load to reach three percent from the stated
sharp-reflection box: `R` in `[0.36, 0.57]` with
`R / (1 + t) = 0.03` forces load `t` in `[11, 18]`. Large; carbon
alone does not supply it. -/
theorem load_to_3pct_bounds {r t : Rat}
    (hr1 : 36 / 100 ≤ r) (hr2 : r ≤ 57 / 100)
    (h : r / (1 + t) = 3 / 100) : 11 ≤ t ∧ t ≤ 18 := by
  have hDenominator : 1 + t ≠ 0 := by
    intro hZero
    rw [hZero] at h
    norm_num at h
  have hc := (div_eq_iff_mul_eq hDenominator).mp h
  constructor <;> grind

/-- Self-similar downscale invariance, exact form: if the
dimensionless width `kw` is unchanged, any attenuation that is a
function of `kw` alone is unchanged. Size alone does not move
reflection; `kw` does, and carbon does not fix the carrier scale. -/
theorem self_similar_invariant (A : Rat → Rat) {kw1 kw2 : Rat}
    (h : kw1 = kw2) : A kw1 = A kw2 := by rw [h]

/-! ## Affine width–load fit

Two prescribed width–load pairs with distinct widths fix the slope
and intercept of any affine model fitting both pairs. -/

theorem two_front_unique {a b a' b' W1 W2 y1 y2 : Rat}
    (hW : W1 ≠ W2)
    (h1 : a * W1 + b = y1) (h2 : a * W2 + b = y2)
    (h1' : a' * W1 + b' = y1) (h2' : a' * W2 + b' = y2) :
    a = a' ∧ b = b' := by
  let f : Rat →ᵃ[Rat] Rat := a • AffineMap.id Rat Rat + AffineMap.const Rat Rat b
  let g : Rat →ᵃ[Rat] Rat := a' • AffineMap.id Rat Rat + AffineMap.const Rat Rat b'
  have hAffine : f = g := AffineMap.ext_of_ne hW
    (by simp [f, g, smul_eq_mul, h1, h1'])
    (by simp [f, g, smul_eq_mul, h2, h2'])
  have hZero : b = b' := by
    simpa [f, g, smul_eq_mul] using congrArg (fun map : Rat →ᵃ[Rat] Rat => map 0) hAffine
  have hOne : a + b = a' + b' := by
    simpa [f, g, smul_eq_mul] using congrArg (fun map : Rat →ᵃ[Rat] Rat => map 1) hAffine
  exact ⟨by grind, hZero⟩

theorem two_front_slope {a b W1 W2 y1 y2 : Rat} (hW : W1 ≠ W2)
    (h1 : a * W1 + b = y1) (h2 : a * W2 + b = y2) :
    a = (y1 - y2) / (W1 - W2) := by
  apply Eq.symm
  rw [div_eq_iff_mul_eq (by grind : W1 - W2 ≠ 0)]
  grind

/-- Third-front prediction: with `a, b` fixed by two fronts, the
load at a third width is forced; measuring it tests the model
instead of refitting it. -/
theorem third_front_predicted {a b W1 W2 W3 y1 y2 : Rat}
    (hW : W1 ≠ W2)
    (h1 : a * W1 + b = y1) (h2 : a * W2 + b = y2) :
    a * W3 + b = y1 + (y1 - y2) / (W1 - W2) * (W3 - W1) := by
  have ha := two_front_slope hW h1 h2
  rw [ha]
  have hne : (W1 - W2 : Rat) ≠ 0 := by grind
  grind

theorem carbon_healing_width_bounds {xi a : ℝ}
    (hxi : 0 ≤ xi) (hxiSq : xi * xi = (xiSqCandidate : ℝ))
    (ha : 0 ≤ a) (haCube : a ^ 3 = 20975 / 10000) :
    (5619 / 10000) * (128 / 100) < xi * a
      ∧ xi * a < (5620 / 10000) * (129 / 100) := by
  obtain ⟨hxi1, hxi2⟩ := xi_bounds_of_sq_eq hxi hxiSq
  obtain ⟨ha1, ha2⟩ := carbon_spacing_bounds_of_cube_eq ha haCube
  exact healing_width_bounds hxi1 hxi2 ha1 ha2

theorem carbon_width_below_spacing {xi a : ℝ}
    (hxi : 0 ≤ xi) (hxiSq : xi * xi = (xiSqCandidate : ℝ))
    (ha : 0 < a) : xi * a < a := by
  have hb := (xi_bounds_of_sq_eq hxi hxiSq).2
  exact healing_width_lt_spacing (hb.trans (by norm_num)) ha

end

end LeanPool.SigmaGeometry
