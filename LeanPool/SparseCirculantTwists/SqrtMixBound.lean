/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SqrtMixBlocks
public import LeanPool.SparseCirculantTwists.SqrtMixDraw

/-! # Sqrt Mix Bound -/

@[expose] public section

noncomputable section
namespace Twist.RootGap.Mixer
open Finset

theorem mult_count {M s : ℕ} (hs : 0 < s) :
    M / s ≤ ((range M).filter (fun j => s ∣ (j + 1))).card := by
  have h : (Icc 1 (M / s)).card ≤ ((range M).filter (fun j => s ∣ (j + 1))).card := by
    apply card_le_card_of_injOn (fun i : ℕ => s * i - 1)
    · intro i hi
      obtain ⟨hl, hu⟩ := mem_Icc.mp hi
      have hp : 0 < s * i := Nat.mul_pos hs hl
      have hq : s * i ≤ M := (Nat.mul_le_mul_left s hu).trans (Nat.mul_div_le M s)
      change s * i - 1 ∈ (range M).filter (fun j => s ∣ j + 1)
      rw [mem_filter, mem_range, Nat.sub_add_cancel hp]
      exact ⟨by omega, dvd_mul_right _ _⟩
    · intro i hi j hj he
      have hi' := Nat.mul_pos hs (mem_Icc.mp hi).1
      have hj' := Nat.mul_pos hs (mem_Icc.mp hj).1
      change s * i - 1 = s * j - 1 at he
      exact Nat.eq_of_mul_eq_mul_left hs (by omega)
  simpa [Nat.card_Icc] using h

theorem mult_mean {M s : ℕ} {g : ℕ → ℝ} {b : ℝ} (hm : 0 < M) (hs : 0 < s)
    (hb : 1 / 2 ≤ b) (hg : ∀ j ∈ range M, g j ≤ b)
    (hz : ∀ j ∈ range M, s ∣ j + 1 → g j = 0) :
    (∑ j ∈ range M, g j) / (M : ℝ) ≤ b - (if s ≤ M then 1 / (s : ℝ) else 0) / 4 := by
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  split
  next h =>
    let C := ((range M).filter (fun j => s ∣ j + 1)).card
    have hc : M ≤ 2 * C * s := by
      have h₁ : M / s ≤ C := mult_count hs
      have h₂ : 1 ≤ M / s := (Nat.le_div_iff_mul_le hs).mpr (by simpa)
      have h₃ : s ≤ s * (M / s) := Nat.le_mul_of_pos_right _ h₂
      have h₄ : s * (M / s) ≤ s * C := Nat.mul_le_mul_left s h₁
      have h₅ := Nat.mod_lt M hs
      have h₆ := Nat.div_add_mod M s
      rw [mul_assoc, mul_comm C s]
      omega
    have hc' : (M : ℝ) ≤ 2 * C * (s : ℝ) := by exact_mod_cast hc
    have hf : (M : ℝ) * (1 / (s : ℝ) / 4) ≤ C * (1 / 2: ℝ) := by
      rw [show (M : ℝ) * (1 / (s : ℝ) / 4) = (M : ℝ) / (s * 4) by ring,
        show (C : ℝ) * (1 / 2: ℝ) = (C : ℝ) / 2 by ring, div_le_div_iff₀ (by positivity)
          (by norm_num)]
      linarith only [hc']
    have ht : ∑ j ∈ range M, (g j + if s ∣ j + 1 then (1 / 2: ℝ) else 0) ≤
        ∑ _ ∈ range M, b := by
      apply sum_le_sum
      intro j hj
      split
      next hd => simpa [hz j hj hd] using hb
      next => simpa using hg j hj
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range,
      nsmul_eq_mul, nsmul_eq_mul] at ht
    rw [div_le_iff₀ hm']
    unfold C at hf
    linarith only [ht, hf]
  next =>
    simp only [zero_div, sub_zero]
    rw [div_le_iff₀ hm', mul_comm b]
    simpa using sum_le_sum hg

/-- The recursive estimate is pointwise in the initial phase. -/
theorem bound {M : ℕ} (hm : 0 < M) (i : ℕ) (x : ℝ) :
    draw M i (bad (radius M) x) ≤ 1 / 2 + 5 / (2 * (M : ℝ)) + (4 / 5: ℝ) ^ i / 2 := by
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  induction i generalizing x with
  | zero =>
    rw [draw, pow_zero]
    linarith [bad_le (radius M) x 1, show (0 : ℝ) ≤ 5 / (2 * M) by positivity]
  | succ i ih =>
    let B := 16 * M * height M i
    have hh := height_pos hm i
    have hB : 16 * M ≤ B := Nat.le_mul_of_pos_right _ hh
    obtain ⟨s, a, hs, hsB, hc, ha⟩ := approx x (show 0 < B by omega)
    have hd := regular hm hB (height_succ M i) hs hsB hc ha
    let b := 1 / 2 + 5 / (2 * (M : ℝ)) + (4 / 5: ℝ) ^ i / 2
    let g (j : ℕ) := draw M i (fun q => bad (radius M) x ((j + 1) * q))
    have hg : ∀ j ∈ range M, g j ≤ b := by
      intro j _
      apply le_of_eq_of_le _ (ih ((↑(j + 1: ℕ): ℝ) * x))
      apply draw_congr hm
      intro q _
      unfold bad
      rw [Nat.cast_mul, show (↑(j + 1: ℕ): ℝ) * q * x = (q : ℝ) * (↑(j + 1: ℕ) * x) by ring]
    have hz : ∀ j ∈ range M, s ∣ j + 1 → g j = 0 := by
      intro j hj hdv
      apply Eq.trans _ (draw_const hm i 0)
      apply draw_congr hm
      intro q hq
      exact rescue hm hh (show B = 16 * M * height M i by rfl) ha (mem_range.mp hj)
        hdv (mem_Icc.mp hq).2 hs
    have hb : 1 / 2 ≤ b := by
      unfold b
      exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right
        (by positivity))
    have ht := mult_mean hm hs hb hg hz
    rw [draw, pow_succ]
    unfold g b at ht
    linarith only [hd, ht, show (0 : ℝ) ≤ (4 / 5: ℝ) ^ i by positivity]

end Twist.RootGap.Mixer
