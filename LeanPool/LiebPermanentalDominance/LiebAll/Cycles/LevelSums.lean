/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.PriceData
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Pooling
import Mathlib.Tactic.FieldSimp

/-! # Partial sums of a decreasing list versus two constant levels

On each of the two intervals the partial sums of the difference are
concave. It therefore suffices to check the ends and the breakpoint.
-/

public section

namespace LiebAll.Cycles.Width

open Finset

variable {i a b j p : ℕ} {f g : ℕ → ℚ}

private theorem signs (_haj : a ≤ j) (_hjb : j ≤ b) (hbi : b ≤ i)
    (hf : AntitoneOn f (Set.Iio i))
    (hg : ∀ s ∈ Ico a b, ∀ t ∈ Ico a b, g s = g t) :
    (∀ s ∈ Ico a j, g s ≤ f s) ∨ ∀ t ∈ Ico j b, f t ≤ g t := by
  by_cases h : ∀ s ∈ Ico a j, g s ≤ f s
  · exact Or.inl h
  push Not at h
  obtain ⟨s,hs,hs'⟩ := h
  right
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hs
  obtain ⟨h₃,h₄⟩ := mem_Ico.mp ht
  rw [← hg s (mem_Ico.mpr ⟨h₁,by omega⟩) t (mem_Ico.mpr ⟨by omega,h₄⟩)]
  exact (hf (show s < i by omega) (show t < i by omega) (by omega)).trans hs'.le

private theorem prefix_bound (haj : a ≤ j) (hjb : j ≤ b) (hbi : b ≤ i)
    (hf : AntitoneOn f (Set.Iio i))
    (hg : ∀ s ∈ Ico a b, ∀ t ∈ Ico a b, g s = g t)
    (ha : ∑ s ∈ range a, g s ≤ ∑ s ∈ range a, f s)
    (hb : ∑ s ∈ range b, g s ≤ ∑ s ∈ range b, f s) :
    ∑ s ∈ range j, g s ≤ ∑ s ∈ range j, f s := by
  rcases signs haj hjb hbi hf hg with h | h
  · simpa only [sum_range_add_sum_Ico _ haj] using add_le_add ha (sum_le_sum h)
  rw [← sum_range_add_sum_Ico _ hjb, ← sum_range_add_sum_Ico f hjb] at hb
  linarith only [hb,sum_le_sum h]

private theorem suffix (haj : a ≤ j) (hjb : j ≤ b) (hbi : b ≤ i)
    (hf : AntitoneOn f (Set.Iio i))
    (hg : ∀ s ∈ Ico a b, ∀ t ∈ Ico a b, g s = g t)
    (ha : ∑ s ∈ Ico a i, f s ≤ ∑ s ∈ Ico a i, g s)
    (hb : ∑ s ∈ Ico b i, f s ≤ ∑ s ∈ Ico b i, g s) :
    ∑ s ∈ Ico j i, f s ≤ ∑ s ∈ Ico j i, g s := by
  rcases signs haj hjb hbi hf hg with h | h
  · rw [← sum_Ico_consecutive f haj (hjb.trans hbi),
      ← sum_Ico_consecutive g haj (hjb.trans hbi)] at ha
    linarith only [ha,sum_le_sum h]
  simpa only [sum_Ico_consecutive _ hjb hbi] using add_le_add (sum_le_sum h) hb

namespace Levels

/-- The rational height at a site of the two-level profile. -/
@[expose] def value (e : Levels) (p s : ℕ) : ℚ := (e.entry p s : ℚ) / e.den

theorem head_eq (e : Levels) (h : j ≤ p) :
    ∑ s ∈ range j, e.value p s = j * ((e.head:ℚ) / e.den) := by
  have he : ∀ s ∈ range j, e.value p s = (e.head:ℚ) / e.den := by
    intro s hs
    rw [value,entry,ite_eq_left ((mem_range.mp hs).trans_le h)]
  rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]

theorem tail_eq (e : Levels) (p i : ℕ) :
    ∑ s ∈ Ico p i, e.value p s = (↑(i-p:ℕ):ℚ) * ((e.tail:ℚ) / e.den) := by
  have he : ∀ s ∈ Ico p i, e.value p s = (e.tail:ℚ) / e.den := by
    intro s hs
    rw [value,entry,ite_eq_right (not_lt.mpr (mem_Ico.mp hs).1)]
  rw [sum_congr rfl he, sum_const, Nat.card_Ico, nsmul_eq_mul]

theorem total_eq (e : Levels) (p i : ℕ) :
    ∑ s ∈ range i, e.value p s = (e.total p i:ℚ) / e.den := by
  by_cases hp : i ≤ p
  · rw [e.head_eq hp,total,min_eq_right hp,Nat.sub_eq_zero_of_le hp, zero_mul,add_zero,
      Nat.cast_mul,mul_div_assoc]
  have hp' : p ≤ i := by omega
  rw [← sum_range_add_sum_Ico _ hp', e.head_eq le_rfl, e.tail_eq,total,min_eq_left hp',
    Nat.cast_add,Nat.cast_mul,Nat.cast_mul, add_div,mul_div_assoc,mul_div_assoc]

theorem prefix_le (e : Levels) (hf : AntitoneOn f (Set.Iio i))
    (ht : ∑ s ∈ range i, e.value p s ≤ ∑ s ∈ range i, f s)
    (hp : e.head = e.tail ∨ (p < i ∧ ∑ s ∈ range p, e.value p s ≤ ∑ s ∈ range p, f s))
    (hj : j ≤ i) : ∑ s ∈ range j, e.value p s ≤ ∑ s ∈ range j, f s := by
  rcases hp with h | ⟨hp,h⟩
  · apply prefix_bound (Nat.zero_le _) hj le_rfl hf _ (by simp) ht
    intro s _ t _
    simp [value,entry,h]
  rcases le_total j p with h₁ | h₁
  · apply prefix_bound (Nat.zero_le _) h₁ hp.le hf _ (by simp) h
    intro s hs t ht
    simp only [value,entry,ite_eq_left (mem_Ico.mp hs).2,ite_eq_left (mem_Ico.mp ht).2]
  apply prefix_bound h₁ hj le_rfl hf _ h ht
  intro s hs t ht
  simp only [value,entry,ite_eq_right (not_lt.mpr (mem_Ico.mp hs).1),
    ite_eq_right (not_lt.mpr (mem_Ico.mp ht).1)]

theorem suffix_le (e : Levels) (hf : AntitoneOn f (Set.Iio i))
    (ht : ∑ s ∈ range i, f s ≤ ∑ s ∈ range i, e.value p s)
    (hp : e.head = e.tail ∨ (p < i ∧ ∑ s ∈ Ico p i, f s ≤ ∑ s ∈ Ico p i, e.value p s)) :
    Below i f (e.value p) := by
  intro j hj
  have hz : ∑ s ∈ Ico 0 i, f s ≤ ∑ s ∈ Ico 0 i, e.value p s := by simpa using ht
  rcases hp with h | ⟨hp,h⟩
  · apply suffix (Nat.zero_le _) hj le_rfl hf _ hz (by simp)
    intro s _ t _
    simp [value,entry,h]
  rcases le_total j p with h₁ | h₁
  · apply suffix (Nat.zero_le _) h₁ hp.le hf _ hz h
    intro s hs t ht
    simp only [value,entry,ite_eq_left (mem_Ico.mp hs).2,ite_eq_left (mem_Ico.mp ht).2]
  apply suffix h₁ hj le_rfl hf _ h (by simp)
  intro s hs t ht
  simp only [value,entry,ite_eq_right (not_lt.mpr (mem_Ico.mp hs).1),
    ite_eq_right (not_lt.mpr (mem_Ico.mp ht).1)]

end Levels

end LiebAll.Cycles.Width
