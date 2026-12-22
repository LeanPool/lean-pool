/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A cyclic counting bound for marks with no three consecutive

The cycle of length `r` is indexed by `ZMod r`, and the marks form a `Finset (ZMod r)` containing
no three consecutive positions `i, i + 1, i + 2`.

* `three_mul_card_le_of_not_three_consecutive`: `3 k ≤ 2 r`, by summing the at-most-two-marks
  bound over the `r` windows `{i, i + 1, i + 2}`, each mark lying in three windows.
* `card_le_two_mul_sub_three_of_not_three_consecutive`: `k ≤ 2 (r - 3)` for `r ≥ 4`, in `ℤ`.
* `eq_four_of_card_eq_two_mul_sub_three_of_not_three_consecutive`: equality in the last
  inequality forces `r = 4` and `k = 2`.

No geometry enters.
-/

@[expose] public section

namespace KalaiD5

variable {r : ℕ} [NeZero r]

/-- The indicator of a mark, as a natural number. -/
private def mark (S : Finset (ZMod r)) (i : ZMod r) : ℕ := if i ∈ S then 1 else 0

private lemma sum_mark (S : Finset (ZMod r)) : ∑ i, mark S i = S.card := by
  simp [mark]

private lemma sum_mark_add (S : Finset (ZMod r)) (a : ZMod r) :
    ∑ i, mark S (i + a) = S.card :=
  (Equiv.sum_comp (Equiv.addRight a) (mark S)).trans (sum_mark S)

/-- **Cyclic counting bound.** If no three consecutive positions of the cycle `ZMod r` are
marked, then `3 k ≤ 2 r` for the number `k` of marks. -/
theorem three_mul_card_le_of_not_three_consecutive (S : Finset (ZMod r))
    (h : ∀ i : ZMod r, ¬(i ∈ S ∧ i + 1 ∈ S ∧ i + 2 ∈ S)) : 3 * S.card ≤ 2 * r := by
  have hwin : ∀ i : ZMod r, mark S i + mark S (i + 1) + mark S (i + 2) ≤ 2 := by
    intro i
    have := h i
    unfold mark
    split_ifs <;> simp_all
  have hsum : ∑ i : ZMod r, (mark S i + mark S (i + 1) + mark S (i + 2)) ≤ ∑ _i : ZMod r, 2 :=
    Finset.sum_le_sum fun i _ => hwin i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_mark, sum_mark_add, sum_mark_add] at hsum
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
  omega

/-- For a cycle of length `r ≥ 4` with no three consecutive marks, the number of marks is at most
`2 (r - 3)` (integer subtraction). -/
theorem card_le_two_mul_sub_three_of_not_three_consecutive (S : Finset (ZMod r))
    (h : ∀ i : ZMod r, ¬(i ∈ S ∧ i + 1 ∈ S ∧ i + 2 ∈ S)) (hr : 4 ≤ r) :
    (S.card : ℤ) ≤ 2 * ((r : ℤ) - 3) := by
  have := three_mul_card_le_of_not_three_consecutive S h
  omega

/-- Equality in `card_le_two_mul_sub_three_of_not_three_consecutive` forces `r = 4` and `k = 2`
(equality case). -/
theorem eq_four_of_card_eq_two_mul_sub_three_of_not_three_consecutive (S : Finset (ZMod r))
    (h : ∀ i : ZMod r, ¬(i ∈ S ∧ i + 1 ∈ S ∧ i + 2 ∈ S)) (hr : 4 ≤ r)
    (heq : (S.card : ℤ) = 2 * ((r : ℤ) - 3)) : r = 4 ∧ S.card = 2 := by
  have := three_mul_card_le_of_not_three_consecutive S h
  omega

end KalaiD5
