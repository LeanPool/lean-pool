/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthCertificate

/-! # Weak majorization by transfers between pairs of sites

Compare the sums over each final segment with those of a decreasing
target. At the last excess and the next deficit, transfer enough to
make at least one site equal its target. This needs no sorting of the
intermediate lists.
-/

public section

namespace LiebAll.Cycles.Width

open Finset

variable {n i j : ℕ} {x y : ℕ → ℚ}

/-- Positivity of every entry in the prefix used for the product estimate. -/
@[expose] def Positive (n : ℕ) (x : ℕ → ℚ) : Prop := ∀ i < n, 0 < x i

/-- The order on profiles obtained by comparing every suffix sum of the prefix. -/
@[expose] def Below (n : ℕ) (x y : ℕ → ℚ) : Prop :=
  ∀ a ≤ n, ∑ i ∈ Ico a n, x i ≤ ∑ i ∈ Ico a n, y i

/-- The profile obtained by transferring mass d from site i to site j. -/
@[expose] def moved (x : ℕ → ℚ) (i j : ℕ) (d : ℚ) (a : ℕ) :=
  x a - (if i = a then d else 0) + (if j = a then d else 0)

theorem moved_i (x : ℕ → ℚ) (h : i < j) (d : ℚ) : moved x i j d i = x i - d := by
  simp [moved,h.ne']

theorem moved_j (x : ℕ → ℚ) (h : i < j) (d : ℚ) : moved x i j d j = x j + d := by
  simp [moved,h.ne]

theorem moved_other (x : ℕ → ℚ) {a : ℕ} (hi : i ≠ a) (hj : j ≠ a) (d : ℚ) :
    moved x i j d a = x a := by simp [moved,hi,hj]

private theorem find_deficit (h : Below n x y) (hi : i < n) (hxi : y i < x i) :
    ∃ j < n, i < j ∧ x j < y j := by
  by_contra! hn
  apply (h i hi.le).not_gt
  apply sum_lt_sum _ ⟨i,mem_Ico.mpr ⟨le_rfl,hi⟩,hxi⟩
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  rcases hj.eq_or_lt with he | he
  · exact he ▸ hxi.le
  exact hn j hj' he

private theorem moved_below (h : Below n x y)
    (hij : i < j) (hj : j < n) (hx : ∀ a, i < a → a < n → x a ≤ y a)
    {d : ℚ} (hd : d ≤ y j - x j) : Below n (moved x i j d) y := by
  intro a ha
  simp only [moved, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_Ico]
  by_cases hai : a ≤ i
  · rw [ite_eq_left ⟨hai,hij.trans hj⟩, ite_eq_left ⟨hai.trans hij.le,hj⟩, sub_add_cancel]
    exact h a ha
  rw [ite_eq_right (by omega : ¬(a ≤ i ∧ i < n)), sub_zero]
  by_cases haj : a ≤ j
  · rw [ite_eq_left ⟨haj,hj⟩]
    have hmem := mem_Ico.mpr ⟨haj,hj⟩
    rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ y hmem]
    have he : ∑ k ∈ (Ico a n).erase j, x k ≤ ∑ k ∈ (Ico a n).erase j, y k := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk,hk'⟩ := mem_Ico.mp (mem_of_mem_erase hk)
      exact hx k (by omega) hk'
    linarith only [he,hd]
  rw [ite_eq_right (by omega : ¬(a ≤ j ∧ j < n)), add_zero]
  exact h a ha

private def mismatch (n : ℕ) (x y : ℕ → ℚ) :=
  (range n).filter fun i => x i ≠ y i

private theorem mismatch_lt (hij : i < j) (hj : j < n) (hi : y i < x i) (hj' : x j < y j) :
    (mismatch n (moved x i j (min (x i - y i) (y j - x j))) y).card <
      (mismatch n x y).card := by
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨ha,hne⟩ := mem_filter.mp ha
    apply mem_filter.mpr
    refine ⟨ha,?_⟩
    by_cases h₁ : i = a
    · exact h₁ ▸ hi.ne'
    by_cases h₂ : j = a
    · exact h₂ ▸ hj'.ne
    rwa [moved_other _ h₁ h₂] at hne
  intro hs
  rcases le_total (x i-y i) (y j-x j) with h | h
  · have hm := hs (mem_filter.mpr ⟨mem_range.mpr (hij.trans hj),hi.ne'⟩)
    exact (mem_filter.mp hm).2 (by rw [moved_i _ hij, min_eq_left h]; ring)
  have hm := hs (mem_filter.mpr ⟨mem_range.mpr hj,hj'.ne⟩)
  exact (mem_filter.mp hm).2 (by rw [moved_j _ hij, min_eq_right h]; ring)

theorem pooling (F : (ℕ → ℚ) → ℚ)
    (hmono : ∀ x y, Positive n x → (∀ i < n, x i ≤ y i) → F x ≤ F y)
    (hmove : ∀ x, Positive n x → ∀ i j, i < j → j < n →
      ∀ d, 0 ≤ d → x j + d ≤ x i - d → F x ≤ F (moved x i j d))
    (hx : Positive n x) (hy : AntitoneOn y (Set.Iio n)) (h : Below n x y) : F x ≤ F y := by
  induction hm : (mismatch n x y).card using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    by_cases he : ∀ i < n, x i ≤ y i
    · exact hmono x y hx he
    push Not at he
    let s := (range n).filter fun i => y i < x i
    have hs : s.Nonempty := by
      obtain ⟨i,hi,hxi⟩ := he
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hxi⟩⟩
    let i := s.max' hs
    obtain ⟨hi,hxi⟩ := mem_filter.mp (s.max'_mem hs)
    have hin : i < n := mem_range.mp hi
    have ht (a : ℕ) (ha : i < a) (ha' : a < n) : x a ≤ y a := by
      by_contra! hxa
      exact ha.not_ge (le_max' s a (mem_filter.mpr ⟨mem_range.mpr ha',hxa⟩))
    obtain ⟨j,hj,hij,hxj⟩ := find_deficit h hin hxi
    let d := min (x i - y i) (y j - x j)
    have hd : 0 ≤ d := le_min (sub_nonneg.mpr hxi.le) (sub_nonneg.mpr hxj.le)
    have hd' : x j + d ≤ x i - d := by
      have ha : y j ≤ y i := hy hin hj hij.le
      exact (show x j + d ≤ y j by linarith only [show d ≤ y j - x j from min_le_right _ _]).trans
        (ha.trans (by linarith only [show d ≤ x i - y i from min_le_left _ _]))
    apply (hmove x hx i j hij hj d hd hd').trans
    apply ih _ ((mismatch_lt hij hj hxi hxj).trans_eq hm) _
      (moved_below h hij hj ht (min_le_right _ _)) rfl
    intro a ha
    by_cases h₁ : i = a
    · subst a
      rw [moved_i _ hij]
      exact (add_pos_of_pos_of_nonneg (hx j hj) hd).trans_le hd'
    by_cases h₂ : j = a
    · subst a
      rw [moved_j _ hij]
      exact add_pos_of_pos_of_nonneg (hx j hj) hd
    rw [moved_other _ h₁ h₂]
    exact hx a ha

end LiebAll.Cycles.Width
