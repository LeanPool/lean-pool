/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # CH gaussian corridor interval -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace PathLaws.DL

/-- The scalar uniform bound derived in Lean for the split-height input on page 40
of Corwin–Hammond, Lemma 5.13. -/
theorem ch_gaussian_uniform_interval_lower (L ρ vmin vmax : ℝ)
    (hL : 0 ≤ L) (hρ : 0 < ρ) (hvmin : 0 < vmin) (hv : vmin ≤ vmax) :
    ∃ q : ℝ≥0∞, 0 < q ∧ q ≤ 1 ∧
      ∀ (a m : ℝ) (v : NNReal), vmin ≤ (v : ℝ) → (v : ℝ) ≤ vmax →
        |m - a| ≤ L → q ≤ gaussianReal a v (Ioo (m - ρ) (m + ρ)) := by
  -- Bound the density using the extreme variance and displacement.

  let c : ℝ := (Real.sqrt (2 * Real.pi * vmax))⁻¹ *
    Real.exp (-(L + ρ)^2 / (2 * vmin))
  have hvmax : 0 < vmax := lt_of_lt_of_le hvmin hv
  have hc : 0 < c := by dsimp [c]; positivity
  let q : ℝ≥0∞ := min 1 (ENNReal.ofReal c * ENNReal.ofReal (2 * ρ))
  refine ⟨q, ?_, min_le_left _ _, ?_⟩
  · dsimp [q]; exact lt_min zero_lt_one (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne'
    (ENNReal.ofReal_pos.mpr (by linarith)).ne')
  intro a m v hvlo hvhi hm
  have hvpos : 0 < (v : ℝ) := lt_of_lt_of_le hvmin hvlo
  have hvne : v ≠ 0 := by intro h; simp [h] at hvpos
  have hdensity : ∀ z ∈ Ioo (m - ρ) (m + ρ), c ≤ gaussianPDFReal a v z := by
    intro z hz
    have hzbound : |z - a| ≤ L + ρ := by
      have hm' := abs_le.mp hm
      rw [abs_le]
      constructor <;> linarith [hz.1, hz.2, hm'.1, hm'.2]
    have hsquare : (z - a)^2 ≤ (L + ρ)^2 := by
      nlinarith [sq_abs (z - a), abs_nonneg (z - a)]
    have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤ Real.sqrt (2 * Real.pi * vmax) := by
      apply Real.sqrt_le_sqrt
      nlinarith [Real.pi_pos]
    have hexp : -(L + ρ)^2 / (2 * vmin) ≤ -(z - a)^2 / (2 * (v : ℝ)) := by
      have hdiv : (z - a)^2 / (2 * (v : ℝ)) ≤ (L + ρ)^2 / (2 * vmin) := by
        apply div_le_div₀ (sq_nonneg _) hsquare (by positivity)
        · linarith
      simpa only [neg_div] using neg_le_neg hdiv
    dsimp [c, gaussianPDFReal]
    apply mul_le_mul
    · exact inv_le_inv₀ (by positivity) (by positivity) |>.2 hsqrt
    · exact Real.exp_le_exp.mpr hexp
    · positivity
    · positivity
  -- Integrate the uniform density bound over an interval of length `2 * ρ`.
  rw [gaussianReal_apply a hvne]
  calc
    q ≤ ENNReal.ofReal c * ENNReal.ofReal (2 * ρ) := min_le_right _ _
    _ = ∫⁻ _ in Ioo (m - ρ) (m + ρ), ENNReal.ofReal c := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      congr 2
      ring
    _ ≤ ∫⁻ z in Ioo (m - ρ) (m + ρ), gaussianPDF a v z := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact ENNReal.ofReal_le_ofReal (hdensity z hz)

end PathLaws.DL
