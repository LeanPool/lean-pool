/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HarmonicMehlerMass
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! A Gaussian majorant uniform in the start of a positive-time oscillator row. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace C187.PassB

noncomputable section

private theorem harmonicMehlerAxis_symmetric_form {ω t : ℝ}
    (hω : 0 < ω) (ht : 0 < t) (x y : ℝ) :
    let s := Mehler.scale ω t
    let q := Mehler.drift ω t
    harmonicMehlerAxis ω t x y =
      (Real.sqrt 2 / Real.sqrt s / (2 * Real.sqrt Real.pi)) *
        Real.exp (-ω * t / 2 -
          ((1 + q ^ 2) * (x ^ 2 + y ^ 2) - 4 * q * x * y) / (4 * s)) := by
  intro s q
  have hs : 0 < s := Mehler.scale_pos hω ht
  have hscale : 2 * ω * s = 1 - q ^ 2 := by
    dsimp only [s, q, Mehler.scale, Mehler.drift]
    rw [pow_two, ← Real.exp_add, show -ω * t + -ω * t = -(2 * ω) * t by ring]
    field_simp [hω.ne']
  have hfreq : ω = (1 - q ^ 2) / (2 * s) := by
    apply (eq_div_iff (by positivity : 2 * s ≠ 0)).2
    calc
      ω * (2 * s) = 2 * ω * s := by ring
      _ = _ := hscale
  have hdisp : (q * (Real.sqrt 2 * x) - Real.sqrt 2 * y) ^ 2 = 2 * (q * x - y) ^ 2 := by
    rw [show q * (Real.sqrt 2 * x) - Real.sqrt 2 * y = Real.sqrt 2 * (q * x - y) by ring,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : -ω * t / 2 - ω * x ^ 2 / 2 + ω * y ^ 2 / 2 -
      (2 * (q * x - y) ^ 2) / (4 * s) =
      -ω * t / 2 - ((1 + q ^ 2) * (x ^ 2 + y ^ 2) - 4 * q * x * y) / (4 * s) := by
    rw [hfreq]
    field_simp [hs.ne']
    ring
  unfold harmonicMehlerAxis Mehler.axis Mehler.density
  change Real.exp (-ω * t / 2 - ω * x ^ 2 / 2 + ω * y ^ 2 / 2) *
    (Real.sqrt 2 * (Real.exp (-(q * (Real.sqrt 2 * x) - Real.sqrt 2 * y) ^ 2 / (4 * s)) /
      Real.sqrt s / (2 * Real.sqrt Real.pi))) = _
  rw [hdisp]
  calc
    _ = (Real.sqrt 2 / Real.sqrt s / (2 * Real.sqrt Real.pi)) *
        (Real.exp (-ω * t / 2 - ω * x ^ 2 / 2 + ω * y ^ 2 / 2) *
          Real.exp (-(2 * (q * x - y) ^ 2) / (4 * s))) := by ring
    _ = _ := by rw [← Real.exp_add, neg_div, ← sub_eq_add_neg, hexp]

/-- The positive diagonal coefficient left after discarding the squared
difference term of the symmetric harmonic exponent. -/
def harmonicAxisDecay (ω t : ℝ) : ℝ :=
  (1 - Mehler.drift ω t) ^ 2 / (4 * Mehler.scale ω t)

theorem harmonicAxisDecay_pos {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) :
    0 < harmonicAxisDecay ω t := by
  have hq : Mehler.drift ω t < 1 := by
    unfold Mehler.drift
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hω) ht)
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hq)) (mul_pos (by norm_num) (Mehler.scale_pos hω ht))

/-- Each row is bounded by a centered Gaussian of any sufficiently large
variance. The same Gaussian decay is retained in the row start. -/
theorem harmonicMehlerAxis_le_centerGaussian {ω t k : ℝ} (hω : 0 < ω) (ht : 0 < t)
    (hk : 0 < k) (hle : k ≤ harmonicAxisDecay ω t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, harmonicMehlerAxis ω t x y ≤
      C * (gaussianPDFReal 0 ((2 * k)⁻¹).toNNReal x *
        gaussianPDFReal 0 ((2 * k)⁻¹).toNNReal y) := by
  let s := Mehler.scale ω t
  let q := Mehler.drift ω t
  let v := (2 * k)⁻¹
  let D := Real.sqrt 2 / Real.sqrt s / (2 * Real.sqrt Real.pi)
  let r := Real.sqrt (2 * Real.pi * v)
  have hs : 0 < s := Mehler.scale_pos hω ht
  have hq : 0 ≤ q := by dsimp [q, Mehler.drift]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D * r ^ 2, mul_nonneg hD (sq_nonneg r), fun x y => ?_⟩
  have hk' : k * (4 * s) ≤ (1 - q) ^ 2 := (le_div_iff₀ (by positivity)).mp hle
  have hNum : k * (x ^ 2 + y ^ 2) ≤
      ((1 + q ^ 2) * (x ^ 2 + y ^ 2) - 4 * q * x * y) / (4 * s) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      (k * (x ^ 2 + y ^ 2)) * (4 * s) = (k * (4 * s)) * (x ^ 2 + y ^ 2) := by ring
      _ ≤ (1 - q) ^ 2 * (x ^ 2 + y ^ 2) :=
        mul_le_mul_of_nonneg_right hk' (by positivity)
      _ ≤ (1 - q) ^ 2 * (x ^ 2 + y ^ 2) + 2 * q * (x - y) ^ 2 :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  have hArg : -ω * t / 2 -
      ((1 + q ^ 2) * (x ^ 2 + y ^ 2) - 4 * q * x * y) / (4 * s) ≤ -k * (x ^ 2 + y ^ 2) := by
    linarith only [hNum, mul_pos hω ht]
  have hGauss (z : ℝ) : r * gaussianPDFReal 0 v.toNNReal z = Real.exp (-k * z ^ 2) := by
    unfold gaussianPDFReal
    rw [Real.coe_toNNReal _ hv.le, sub_zero]
    change r * (r⁻¹ * Real.exp (-z ^ 2 / (2 * v))) = _
    rw [← mul_assoc r, mul_inv_cancel₀ hr.ne', one_mul]
    congr 1
    dsimp [v]
    field_simp
  rw [harmonicMehlerAxis_symmetric_form hω ht]
  calc
    _ ≤ D * Real.exp (-k * (x ^ 2 + y ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg) hD
    _ = D * (Real.exp (-k * x ^ 2) * Real.exp (-k * y ^ 2)) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ = _ := by
      rw [← hGauss x, ← hGauss y]
      ring

end

end C187.PassB
