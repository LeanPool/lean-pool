/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-! # CH gaussian tail prefactor -/

@[expose] public section
namespace PathLaws.DL

/-- The numerical prefactor-removal step for Corwin–Hammond Lemma 5.9:
combine the complementary tube bound with the Gaussian maximum bound. -/
theorem ch_gaussian_tail_remove_prefactor (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R t : ℝ), 0 < R →
      t ≤ 1-p → t ≤ p⁻¹ * Real.exp (-2 * R^2) →
      t < Real.exp (-c * R^2) := by
  let B : ℝ := 1 + |Real.log p|
  let a : ℝ := -Real.log (1 - p)
  have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg (Real.log p)]
  have ha : 0 < a := by
    dsimp [a]
    have := Real.log_neg (show 0 < 1 - p by linarith) (show 1 - p < 1 by linarith)
    linarith
  let c : ℝ := min (1 / 2) (a / (2 * B^2))
  have hc : 0 < c := lt_min (by norm_num) (div_pos ha (by positivity))
  have hc_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_bound : c * B^2 ≤ a / 2 := by
    have h := min_le_right (1 / 2 : ℝ) (a / (2 * B^2))
    dsimp [c]
    have hB2 : 0 < B^2 := sq_pos_of_pos hB
    have := mul_le_mul_of_nonneg_right h (le_of_lt hB2)
    field_simp at this
    nlinarith
  refine ⟨c, hc, ?_⟩
  intro R t hR htube htail
  by_cases hsmall : R ≤ B
  · -- On the bounded range, the tube supplies a uniform strict gap.
    have hR2 : R^2 ≤ B^2 := by nlinarith
    have hcb : c * R^2 ≤ c * B^2 := mul_le_mul_of_nonneg_left hR2 (le_of_lt hc)
    have hlog : Real.log (1-p) < -c * R^2 := by dsimp [a] at *; nlinarith
    exact lt_of_le_of_lt htube ((Real.log_lt_iff_lt_exp (by linarith : 0 < 1-p)).mp hlog)
  · -- For large R, absorb the prefactor into the Gaussian exponent.
    have hRB : B < R := lt_of_not_ge hsmall
    have hlog : -Real.log p < R^2 := by
      have habs := neg_le_abs (Real.log p)
      have habs0 := abs_nonneg (Real.log p)
      dsimp [B] at hRB
      nlinarith
    have hexp : p⁻¹ * Real.exp (-2 * R^2) =
        Real.exp (-Real.log p - 2 * R^2) := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_log hp]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      rw [show -(2 * R^2) = -2 * R^2 by ring]
    rw [hexp] at htail
    apply lt_of_le_of_lt htail
    apply Real.exp_lt_exp.mpr
    have hR2 : 0 < R^2 := sq_pos_of_pos hR
    nlinarith

end PathLaws.DL
