/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Choosing constants for the covering estimate -/

@[expose] public section

namespace Halving
namespace Prop71

private theorem logb_le_mul_eventually (c : ℝ) (hc : 0 < c) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → Real.logb 2 (B : ℝ) ≤ c * B := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := Real.isLittleO_log_id_atTop.def (c := c * Real.log 2) (mul_pos hc hl2)
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.1 h2
  refine ⟨B₀, fun B hB => ?_⟩
  have h3 := hB₀ B hB
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hB0] at h3
  rw [Real.logb, div_le_iff₀ hl2]
  calc Real.log (B : ℝ) ≤ |Real.log (B : ℝ)| := le_abs_self _
    _ ≤ c * Real.log 2 * B := h3
    _ = c * B * Real.log 2 := by ring

private theorem le_nat_eventually (x : ℝ) : ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → x ≤ (B : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact ⟨n, fun B hB => hn.trans (by exact_mod_cast hB)⟩

private theorem exists_two_pow_ge (x : ℝ) : ∃ k : ℕ, x ≤ (2 : ℝ) ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (one_lt_two : (1 : ℝ) < 2)
  exact ⟨k, hk.le⟩

theorem num_half (L : ℝ) : ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
    (B : ℝ) / 2 ≤ B - L - 10 * Real.logb 2 B := by
  obtain ⟨B₁, h₁⟩ := logb_le_mul_eventually (1 / 40) (by norm_num)
  obtain ⟨B₂, h₂⟩ := le_nat_eventually (4 * L)
  refine ⟨max B₁ B₂, fun B hB => ?_⟩
  have e₁ := h₁ B (le_trans (le_max_left _ _) hB)
  have e₂ := h₂ B (le_trans (le_max_right _ _) hB)
  linarith

theorem num_log (M a : ℝ) (ha : 0 < a) : ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
    1 ≤ B ∧ M * (1 + 14 * Real.logb 2 B) ≤ a * B := by
  have hK : 0 < |M| + 1 := by positivity
  obtain ⟨B₁, h₁⟩ := logb_le_mul_eventually (a / (28 * (|M| + 1))) (by positivity)
  obtain ⟨B₂, h₂⟩ := le_nat_eventually (2 * (|M| + 1) / a)
  obtain ⟨B₃, h₃⟩ := le_nat_eventually 1
  refine ⟨max B₁ (max B₂ B₃), fun B hB => ?_⟩
  have e₁ := h₁ B (le_trans (le_max_left _ _) hB)
  have e₂ := h₂ B (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB)
  have e₃ := h₃ B (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB)
  have hB1 : (1 : ℝ) ≤ B := e₃
  have hlog : 0 ≤ Real.logb 2 (B : ℝ) := Real.logb_nonneg one_lt_two hB1
  refine ⟨by exact_mod_cast hB1, ?_⟩
  have hK2 : |M| + 1 ≤ a * B / 2 := by
    rw [div_le_iff₀ ha] at e₂
    nlinarith
  have hK3 : (|M| + 1) * (14 * Real.logb 2 (B : ℝ)) ≤ a * B / 2 := by
    have : (|M| + 1) * (14 * Real.logb 2 (B : ℝ))
        ≤ (|M| + 1) * (14 * (a / (28 * (|M| + 1)) * B)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      linarith
    calc (|M| + 1) * (14 * Real.logb 2 (B : ℝ))
        ≤ (|M| + 1) * (14 * (a / (28 * (|M| + 1)) * B)) := this
      _ = a * B / 2 := by field_simp; ring
  have hM : M ≤ |M| + 1 := by linarith [le_abs_self M]
  have h14 : 0 ≤ 1 + 14 * Real.logb 2 (B : ℝ) := by linarith
  calc M * (1 + 14 * Real.logb 2 (B : ℝ))
      ≤ (|M| + 1) * (1 + 14 * Real.logb 2 (B : ℝ)) := mul_le_mul_of_nonneg_right hM h14
    _ = (|M| + 1) + (|M| + 1) * (14 * Real.logb 2 (B : ℝ)) := by ring
    _ ≤ a * B := by linarith

theorem num_pow7 (a b : ℝ) (ha : 0 < a) : ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → b ≤ a * (B : ℝ) ^ 7 := by
  obtain ⟨B₁, h₁⟩ := le_nat_eventually (b / a)
  obtain ⟨B₂, h₂⟩ := le_nat_eventually 1
  refine ⟨max B₁ B₂, fun B hB => ?_⟩
  have e₁ := h₁ B (le_trans (le_max_left _ _) hB)
  have e₂ : (1 : ℝ) ≤ B := h₂ B (le_trans (le_max_right _ _) hB)
  have h7 : (B : ℝ) ≤ (B : ℝ) ^ 7 := le_self_pow₀ e₂ (by norm_num)
  rw [div_le_iff₀ ha] at e₁
  nlinarith

theorem num_two_pow (a b : ℝ) (ha : 0 < a) : ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → b < a * 2 ^ B := by
  obtain ⟨n, hn⟩ := exists_nat_gt (b / a)
  refine ⟨n, fun B hB => ?_⟩
  have e₁ : b / a < (B : ℝ) := lt_of_lt_of_le hn (by exact_mod_cast hB)
  have e₂ : (B : ℝ) < 2 ^ B := by exact_mod_cast Nat.lt_two_pow_self
  rw [div_lt_iff₀ ha] at e₁
  nlinarith

theorem num_c (A t : ℝ) (ht : 0 < t) : ∃ m : ℕ,
    6 / 2 ^ m + 2 * ((2 ^ m + 2) / 2 ^ (2 * m)) ≤ t ∧ 2 * ((A + 2) / 2 ^ (2 * m)) ≤ 1 / 16 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max (max (12 / t) (32 * (|A| + 2))) 1)
    (one_lt_two : (1 : ℝ) < 2)
  set x : ℝ := 2 ^ m with hx
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_right _ _) hm
  have hx2 : 12 / t < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hx3 : 32 * (|A| + 2) < x :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hx0 : 0 < x := by linarith
  have hsq : (2 : ℝ) ^ (2 * m) = x * x := by rw [hx, two_mul, pow_add]
  refine ⟨m, ?_, ?_⟩
  · rw [hsq]
    have e : 6 / x + 2 * ((x + 2) / (x * x)) = 8 / x + 4 / (x * x) := by
      field_simp; ring
    rw [e]
    have e1 : 4 / (x * x) ≤ 4 / x := by
      apply div_le_div_of_nonneg_left (by norm_num) hx0
      nlinarith
    have e2 : 12 / x ≤ t := by
      rw [div_le_iff₀ hx0]
      rw [div_lt_iff₀ ht] at hx2
      linarith
    have e3 : 8 / x + 4 / x = 12 / x := by ring
    linarith
  · rw [hsq]
    have hA : 0 ≤ |A| := abs_nonneg A
    have hA2 : A + 2 ≤ |A| + 2 := by linarith [le_abs_self A]
    have hxx : 32 * (|A| + 2) ≤ x * x := by nlinarith
    have hxxpos : 0 < x * x := by positivity
    have : (A + 2) / (x * x) ≤ 1 / 32 := by
      rw [div_le_iff₀ hxxpos]
      linarith
    linarith

theorem num_q (t : ℝ) (ht : 0 < t) : ∃ k : ℕ, 8 / (2 : ℝ) ^ k ≤ t := by
  obtain ⟨k, hk⟩ := exists_two_pow_ge (8 / t)
  refine ⟨k, ?_⟩
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ ht] at hk
  linarith

end Prop71
end Halving
