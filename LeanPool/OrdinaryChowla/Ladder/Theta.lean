/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # A prime count uniform in shrinking relative widths -/

@[expose] public section
noncomputable section
open Filter Finset

namespace Chowla.Ladder

/-- The sole prime number theorem input for short multiplicative bands. -/
def Theta : Prop :=
  ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ x / (Real.log x) ^ 2

theorem pow_lower {ξ : ℝ} (h : 0 ≤ ξ) : 1 + ξ / 2 ≤ (2 : ℝ) ^ ξ := by
  have hlog : 1 / 2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Real.rpow_def_of_pos (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hlog h, Real.add_one_le_exp (Real.log 2 * ξ)]

/-- Strict containment suffices, so integer endpoints may be excluded.
The test set P may also contain arbitrary additional integers. -/
theorem Theta.count (h : Theta) :
    ∀ᶠ X : ℝ in atTop, ∀ (ξ : ℝ) (P : Finset ℕ),
      100 / (Real.log X) ^ 2 ≤ ξ → ξ ≤ 1 →
      (∀ p : ℕ, Nat.Prime p → X < p → (p : ℝ) < X * (2 : ℝ) ^ ξ → p ∈ P) →
      X * ξ ≤ 32 * (P.card : ℝ) * Real.log X := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℝ)] with X hx hx'
  intro ξ P hl hu hm
  have hX : 0 < X := by linarith
  have hlog := Real.log_pos (by linarith : 1 < X)
  have hξ : 0 < ξ := (by positivity : 0 < 100 / (Real.log X) ^ 2).trans_le hl
  let Y := X + X * ξ / 4
  have hxy : X ≤ Y := by unfold Y; linarith [mul_pos hX hξ]
  have hy : Y ≤ 2 * X := by unfold Y; nlinarith
  have ht : Y < X * (2 : ℝ) ^ ξ := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (pow_lower hξ.le) hX.le)
    unfold Y
    nlinarith
  have hlo : X * ξ / 8 ≤ Chebyshev.theta Y - Chebyshev.theta X := by
    have h₁ := (abs_le.mp (hN X hx)).2
    have h₂ := (abs_le.mp (hN Y (hx.trans hxy))).1
    have he : X / (Real.log X) ^ 2 ≤ X * ξ / 100 := by
      have hv := mul_le_mul_of_nonneg_left hl hX.le
      rw [← mul_div_assoc] at hv
      rw [← mul_one_div]
      linarith [show X * (1 / Real.log X ^ 2) = (X * 100 / Real.log X ^ 2) / 100 by ring]
    have hf : Y / (Real.log Y) ^ 2 ≤ 2 * (X * ξ / 100) := by
      calc
        _ ≤ 2 * X / (Real.log X) ^ 2 := div_le_div₀ (by positivity) hy
          (by positivity) (pow_le_pow_left₀ hlog.le (Real.log_le_log hX hxy) _)
        _ ≤ _ := by rw [mul_div_assoc]; linarith
    unfold Y at *
    linarith [mul_pos hX hξ]
  let S := (Ioc 0 ⌊X⌋₊).filter Nat.Prime
  let T := (Ioc 0 ⌊Y⌋₊).filter Nat.Prime
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
    obtain ⟨h₃, h₄⟩ := mem_Ioc.mp h₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₃, h₄.trans (Nat.floor_mono hxy)⟩, h₂⟩
  have hmem (p : ℕ) (hp : p ∈ T \ S) : p ∈ P ∧ Real.log p ≤ 2 * Real.log X := by
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    obtain ⟨h₃, h₄⟩ := mem_filter.mp h₁
    obtain ⟨h₅, h₆⟩ := mem_Ioc.mp h₃
    have h₇ : ⌊X⌋₊ < p := lt_of_not_ge (fun hh =>
      h₂ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₅, hh⟩, h₄⟩))
    have h₈ := (Nat.le_floor_iff (hX.le.trans hxy)).mp h₆
    refine ⟨hm p h₄ ((Nat.floor_lt hX.le).mp h₇) (h₈.trans_lt ht), ?_⟩
    have h₉ := Real.log_le_log (by positivity : 0 < (p : ℝ))
      (h₈.trans (hy.trans (show 2 * X ≤ X ^ 2 by nlinarith)))
    rw [Real.log_pow] at h₉
    simpa using h₉
  have hc : (T\S).card ≤ P.card := card_le_card (fun p hp => (hmem p hp).1)
  have hhi : Chebyshev.theta Y - Chebyshev.theta X ≤ (P.card : ℝ) * (2 * Real.log X) := by
    change (∑ p ∈ T, Real.log p) - (∑ p ∈ S, Real.log p) ≤ _
    rw [← sum_sdiff_eq_sub hsub]
    calc
      _ ≤ ∑ _ ∈ T\S, 2 * Real.log X := sum_le_sum fun p hp => (hmem p hp).2
      _ = ((T\S).card : ℝ) * (2 * Real.log X) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
  linarith [mul_pos hX hξ]

end Chowla.Ladder
