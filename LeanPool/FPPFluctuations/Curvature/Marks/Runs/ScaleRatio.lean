/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scale ratios on spans shorter than `K ^ (3/4)` and the lower bound on short units. -/

public section

namespace FPPCurvature

open Filter

theorem runs_short_ratio_bound {c Q Qm k s r α m : ℝ}
    (hc : 0 < c) (hQ : 0 < Q) (hk : 0 < k) (hs : 0 < s) (hr : 0 < r)
    (hm : 0 < m) (hα : α ≤ 1) (hlen : s * k = α * r)
    (hspan : m < k ^ (3 / 4 : ℝ))
    (hg : c * (r / (m * s)) ^ (1 / 10 : ℝ) * Qm ≤ Q) :
    Qm / Q ≤ c⁻¹ * k ^ (-(1 / 40 : ℝ)) := by
  have hh : k ^ (1 / 4 : ℝ) ≤ r / (m * s) := by
    apply (le_div_iff₀ (mul_pos hm hs)).2
    have h₁ := mul_le_mul_of_nonneg_left hspan.le (Real.rpow_nonneg hk.le (1 / 4 : ℝ))
    rw [← Real.rpow_add hk, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at h₁
    calc
      _ = (k ^ (1 / 4 : ℝ) * m) * s := by rw [mul_assoc]
      _ ≤ k * s := mul_le_mul_of_nonneg_right h₁ hs.le
      _ = α * r := by rwa [mul_comm]
      _ ≤ r := mul_le_of_le_one_left hr.le hα
  have hx : 0 < r / (m * s) := div_pos hr (mul_pos hm hs)
  have hc' : 0 < c * (r / (m * s)) ^ (1 / 10 : ℝ) := mul_pos hc (Real.rpow_pos_of_pos hx _)
  have hdiv : Qm / Q ≤ (c * (r / (m * s)) ^ (1 / 10 : ℝ))⁻¹ := by
    apply (div_le_iff₀ hQ).2
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hc').2 (by simpa only [mul_comm Qm] using hg)
  have he : c⁻¹ * k ^ (-(1 / 40 : ℝ)) = (c * k ^ (1 / 40 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hk.le, mul_inv]
  rw [he]
  refine hdiv.trans ((inv_le_inv₀ hc' (mul_pos hc (Real.rpow_pos_of_pos hk _))).2 ?_)
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [show (1 / 40 : ℝ) = 1 / 4 * (1 / 10) by norm_num, Real.rpow_mul hk.le]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hk.le (1 / 4 : ℝ)) hh (by norm_num)

theorem runs_length_threshold {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, max 1 B ≤ c * (k : ℝ) ^ (1 / 4 : ℝ) := by
  have he := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop (max 1 B / c)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually he)
  refine ⟨k₀, fun k hk => ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hc).1 (hk₀ k hk)

end FPPCurvature
