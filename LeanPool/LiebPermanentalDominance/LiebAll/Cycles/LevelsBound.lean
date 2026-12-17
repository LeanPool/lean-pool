/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LevelSums
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.PriceCheck
import Mathlib.Tactic.FieldSimp

/-! # Checking the mean and the sum over columns beyond the square -/

public section

namespace LiebAll.Cycles.Width

open Finset

variable {v : Prices} {e : Levels} {i j : ℕ} {f : ℕ → ℚ}

/-- The bounds and monotonicity required of a removal profile. -/
structure Heights (v : Prices) (i : ℕ) (f : ℕ → ℚ) : Prop where
  anti : AntitoneOn f (Set.Iio i)
  lower : ∀ s < i, 1 ≤ f s
  upper : ∀ s < i, f s ≤ (↑(v.q-i+v.R:ℕ):ℚ)
  count : i ≤ v.q
  count_extra : i ≤ v.R+1+v.E
  total : ∑ s ∈ range i, f s ≤ v.maxSum i
  remaining : ∑ s ∈ Ico (v.R+1) i, f s ≤ v.offSquare i

theorem Levels.basic_ok (h : e.basic v i = true) :
    0 < e.den ∧ 0 < e.tail ∧ e.tail ≤ e.head ∧ e.head ≤ (v.q-i+v.R)*e.den :=
  of_decide_eq_true h

theorem Levels.entry_ok (h : e.basic v i = true) (p s : ℕ) :
    0 < e.entry p s ∧ e.entry p s ≤ (v.q-i+v.R)*e.den := by
  obtain ⟨_,h₁,h₂,h₃⟩ := Levels.basic_ok h
  unfold entry
  split <;> omega

theorem Levels.anti (h : e.basic v i = true) (p : ℕ) : Antitone (e.value p) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  have h' := (Levels.basic_ok h).2.2.1
  unfold entry
  split_ifs <;> omega

theorem Heights.low (hf : Heights v i f) (hD : 0 < v.D)
    (ht : e.testLow v i j = true)
    (hlo : (↑(i * j : ℕ) : ℚ) ≤ (∑ s ∈ range i, f s) * v.D) :
    ∀ a ≤ i, ∑ s ∈ range a, e.value (v.R+1) s ≤ ∑ s ∈ range a, f s := by
  simp only [Levels.testLow, Bool.and_eq_true, decide_eq_true_eq] at ht
  have hd := (Levels.basic_ok ht.1).1
  intro a ha
  apply e.prefix_le hf.anti _ _ ha
  · rw [Levels.total_eq]
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hD : (0:ℚ) < v.D)
    apply le_trans _ hlo
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact_mod_cast ht.2.1
  rcases ht.2.2 with h | ⟨hpi,h⟩
  · exact Or.inl h
  refine Or.inr ⟨hpi,?_⟩
  rw [Levels.head_eq _ le_rfl]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hD : (0:ℚ) < v.D)
  have h₁ : (((v.R+1:ℕ):ℚ)*(e.head/e.den) + v.offSquare i)*v.D ≤ ↑(i*j:ℕ) := by
    have hh := Nat.cast_le (α := ℚ) |>.mpr h
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hh ⊢
    field_simp
    linarith only [hh]
  have h₂ := h₁.trans hlo
  rw [← sum_range_add_sum_Ico _ hpi.le] at h₂
  linarith only [h₂, mul_le_mul_of_nonneg_right hf.remaining (Nat.cast_nonneg v.D)]

theorem Heights.high (hf : Heights v i f) (hD : 0 < v.D)
    (ht : e.testHigh v i j = true)
    (hhi : (∑ s ∈ range i, f s) * v.D ≤ (↑(i * (j + 1) : ℕ) : ℚ)) :
    Below i f (e.value (v.R+1)) := by
  simp only [Levels.testHigh, Bool.and_eq_true, decide_eq_true_eq] at ht
  have hd := (Levels.basic_ok ht.1).1
  apply e.suffix_le hf.anti
  · rw [Levels.total_eq]
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hD : (0:ℚ) < v.D)
    apply le_trans _ (show (↑(min (i*(j+1)) (v.maxSum i*v.D):ℕ):ℚ) ≤
      (e.total (v.R+1) i:ℚ) / e.den * v.D by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact_mod_cast ht.2.1)
    rw [Nat.cast_min, Nat.cast_mul (v.maxSum i)]
    exact le_min hhi (mul_le_mul_of_nonneg_right hf.total (Nat.cast_nonneg _))
  rcases ht.2.2 with h | ⟨hpi,h⟩
  · exact Or.inl h
  refine Or.inr ⟨hpi,hf.remaining.trans ?_⟩
  rw [Levels.tail_eq, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast h

end LiebAll.Cycles.Width
