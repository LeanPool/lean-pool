/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Boxes

/-! # Radii in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart

theorem two_pow_mono {i j : ℕ} (le : i ≤ j) : (2 : ℝ) ^ i ≤ 2 ^ j :=
  pow_le_pow_right₀ (by norm_num) le

/-- The stacked strings and signed word estimate both use a radius
with a linear exponent. The additional 34 bits per stage pay for growth. -/
def halvings (D : ℕ) := 162 * (D + 1)

theorem scale_reached (D : ℕ) :
    (1 / 1000 : ℝ) / 2 ^ (halvings D) ≤ linearRadius D / growth D := by
  rw [linearRadius, div_div, div_div]
  apply one_div_le_one_div_of_le (by have := growth_pos D; positivity)
  have e := mul_le_mul_of_nonneg_left (growth_le_pow D)
    (by positivity : 0 ≤ (2 : ℝ) ^ (128 * (D + 1)))
  rw [← pow_add] at e
  exact e.trans ((two_pow_mono (show 128 * (D + 1) + 34 * D ≤ halvings D by
    unfold halvings; omega)).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

end BGT.Local.Chart
