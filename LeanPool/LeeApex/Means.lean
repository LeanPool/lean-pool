/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

/-! Arithmetic and geometric means for seven costs and for the two edge orders. -/

@[expose] public section

namespace Apex

private theorem paired_powers {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a ^ n * b ^ n ≤ ((a + b) / 2) ^ (2 * n) := by
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ (mul_nonneg ha hb) (by linarith only [sq_nonneg (a - b)]) n

private theorem mean_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b * c * d ≤ ((a + b + c + d) / 4) ^ 4 := by
  rw [mul_assoc (a * b) c d]
  have h₁ := paired_powers ha hb 1
  have h₂ := paired_powers hc hd 1
  simp only [pow_one] at h₁ h₂
  refine (mul_le_mul h₁ h₂ (mul_nonneg hc hd) (by positivity)).trans ?_
  have he : ((a + b) / 2 + (c + d) / 2) / 2 = (a + b + c + d) / 4 := by ring
  rw [← he]
  exact paired_powers (by positivity) (by positivity) 2

theorem mean_seven {a b c d e f g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    a * b * c * d * e * f * g ≤ ((a + b + c + d + e + f + g) / 7) ^ 7 := by
  let z := (a + b + c + d + e + f + g) / 7
  have hz : 0 ≤ z := by unfold z; positivity
  rcases hz.eq_or_lt with h | h
  · have h₀ : a = 0 := by unfold z at h; linarith
    rw [h₀]
    simp only [zero_mul]
    positivity
  apply (mul_le_mul_iff_left₀ h).mp
  have hm : ((a + b + c + d) / 4 + (e + f + g + z) / 4) / 2 = z := by unfold z; ring
  calc
    _ = (a * b * c * d) * (e * f * g * z) := by simp only [mul_assoc]
    _ ≤ ((a + b + c + d) / 4) ^ 4 * ((e + f + g + z) / 4) ^ 4 :=
      mul_le_mul (mean_four ha hb hc hd) (mean_four he hf hg hz)
        (by positivity) (by positivity)
    _ ≤ (((a + b + c + d) / 4 + (e + f + g + z) / 4) / 2) ^ (2 * 4) :=
      paired_powers (by positivity) (by positivity) 4
    _ = _ := by rw [hm]; exact pow_succ z 7

theorem pair_mean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 ≤ (a / 7) ^ 7 * (b / 7) ^ 7) : 14 ≤ a + b := by
  have h := hp.trans (paired_powers (by positivity) (by positivity) 7)
  have h₀ : (1 : ℝ) ^ (2 * 7 : ℕ) ≤ ((a / 7 + b / 7) / 2) ^ (2 * 7 : ℕ) := by simpa using h
  have hm := le_of_pow_le_pow_left₀ (by decide : 2 * 7 ≠ 0) (by positivity) h₀
  linarith only [hm]

end Apex
