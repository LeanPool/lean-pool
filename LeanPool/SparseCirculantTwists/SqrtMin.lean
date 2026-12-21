/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SqrtScale
public import LeanPool.SparseCirculantTwists.SqrtCountSmall

/-! # Sqrt Min -/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower Finset

/-- Existence at every scale of a distribution on multipliers with the required mixing bound. -/
def Mixing (n : ℕ) : Prop :=
  ∀ l : ℕ, ∃ π : ℕ → ℝ, (∀ q, 0 ≤ π q) ∧
    (∑ q ∈ Icc 1 (qmax l), π q) = 1 ∧
    ∀ y : ZMod n, (∑ q ∈ Icc 1 (qmax l),
      if 1 / 4 - margin l < rho ((q: ZMod n) * y) then π q else 0) ≤ 1 / 2 + err l

variable {n : ℕ} [NeZero n]

/-- Number of coordinates outside the retained phase interval after multiplying mode `k` by `q`.
-/
def dropCount (s : Finset (ZMod n)) (t : ℕ) (k : ZMod n) (q : ℕ) :=
  (missed s (margin t) ((q: ZMod n) * k)).card

omit [NeZero n] in
theorem best_exists (s : Finset (ZMod n)) (t : ℕ) (k : ZMod n) :
    ∃ h : ℕ, (∃ q ∈ Icc 1 (qmax t), dropCount s t k q = h) ∧
      ∀ q ∈ Icc 1 (qmax t), h ≤ dropCount s t k q := by
  obtain ⟨q, hq, h⟩ := exists_min_image (Icc 1 (qmax t)) (dropCount s t k)
    ⟨1, mem_Icc.mpr ⟨le_rfl, qmax_pos t⟩⟩
  exact ⟨_, ⟨q, hq, rfl⟩, h⟩

/-- Minimum number of dropped coordinates over the permitted multipliers. -/
def best (s : Finset (ZMod n)) (t : ℕ) (k : ZMod n) :=
  Classical.choose (best_exists s t k)

theorem best_spec (s : Finset (ZMod n)) (t : ℕ) (k : ZMod n) :
    (∃ q : ℕ, 1 ≤ q ∧ q ≤ qmax t ∧
      (missed s (margin t) ((q: ZMod n) * k)).card = best s t k) ∧
    best s t k ≤ (support s (cutoff t) k).card := by
  obtain ⟨⟨q, hq, he⟩, _⟩ := Classical.choose_spec (best_exists s t k)
  obtain ⟨h1, h2⟩ := mem_Icc.mp hq
  change dropCount s t k q = best s t k at he
  refine ⟨⟨q, h1, h2, he⟩, ?_⟩
  rw [← he, dropCount, missed_support (margin_small t) (cutoff_mul t).le h1 h2]
  exact card_filter_le _ _

theorem best_bound (H : Mixing n) (s : Finset (ZMod n)) (t : ℕ)
    (k : ZMod n) (l : ℕ) (hl : l ≤ t) :
    (best s t k: ℝ) ≤ (1 / 2 + err l) * (support s (cutoff l) k).card := by
  obtain ⟨π, hp, hs, hu⟩ := H l
  let J := support s (cutoff l) k
  have hq (q : ℕ) (h : q ∈ Icc 1 (qmax l)) :
      (best s t k: ℝ) * π q ≤ ∑ a ∈ J,
        if 1 / 4 - margin l < rho ((q: ZMod n) * (k * a)) then π q else 0 := by
    obtain ⟨h1, h2⟩ := mem_Icc.mp h
    have h3 := (Classical.choose_spec (best_exists s t k)).2 q
      (mem_Icc.mpr ⟨h1, h2.trans (qmax_mono hl)⟩)
    have hh : best s t k ≤ (missed J (margin l) ((q: ZMod n) * k)).card := by
      refine h3.trans ?_
      unfold dropCount
      have h4 : missed s (margin l) ((q: ZMod n) * k) = missed J (margin l) ((q: ZMod n) * k) :=
        missed_support (margin_small l) (cutoff_mul l).le h1 h2 k
      rw [← h4]
      apply card_le_card
      intro a ha
      obtain ⟨ha, hgt⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha, lt_of_le_of_lt (sub_le_sub_left (margin_anti hl) _) hgt⟩
    have h5 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh : (best s t k: ℝ) ≤ _) (hp q)
    refine h5.trans_eq ?_
    simp only [← mul_assoc, ← sum_filter, sum_const, nsmul_eq_mul, missed]
  have htot := sum_le_sum hq
  rw [← mul_sum, hs, mul_one, sum_comm] at htot
  refine htot.trans ?_
  calc
    _ ≤ ∑ _a ∈ J, (1 / 2 + err l) := sum_le_sum fun a _ => hu (k * a)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem cutoff_anti {i l : ℕ} (h : i ≤ l) : cutoff l ≤ cutoff i := by
  have h1 := qmax_pos i
  have h2 := margin_pos i
  unfold cutoff
  have h3 : (qmax i : ℝ) ≤ qmax l := Nat.cast_le.mpr (qmax_mono h)
  have h4 : (0 : ℝ) < qmax i := Nat.cast_pos.mpr h1
  exact (div_le_div_of_nonneg_right (margin_anti h) (le_trans h4.le h3)).trans
    (div_le_div_of_nonneg_left h2.le h4 h3)

end Twist.RootGap
