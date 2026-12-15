/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.List.Zip
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Helper lemmas for `row_recorded_travel`

Two elementary facts: the sum of successive differences along a list `map f (range n)` started at
a point `p` is the finite sum of the differences with the predecessor, and an increment of `k`
over a block is bounded by the variation of `k` on the block.  Combining them bounds the travel
cost of the recorded sites by the number of blocks plus the variation.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.RowRecordedTravelAux

open Finset

/-- The sum of `zipWith g` of a mapped range against its shift by `p` is the sum over the range of
`g` applied to each entry and its predecessor (with `p` the predecessor of the first entry). -/
theorem sum_zipWith_range {α : Type*} (g : α → α → ℤ) :
    ∀ (n : ℕ) (f : ℕ → α) (p : α),
      ((List.zipWith g ((List.range n).map f) (p :: (List.range n).map f)).sum : ℤ) =
        ∑ v ∈ Finset.range n, g (f v) (if v = 0 then p else f (v - 1)) := by
  intro n
  induction n with
  | zero => intro f p; simp
  | succ n ih =>
    intro f p
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [List.zipWith_cons_cons, List.sum_cons]
    have h := ih (f ∘ Nat.succ) (f 0)
    rw [h, Finset.sum_range_succ' _ n]
    simp only [Function.comp_apply, ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases v with _ | v
    · simp
    · simp

/-- An increment of `k` over `[a, c]` is bounded by the variation of `k` on `(a, c]`. -/
theorem abs_sub_le_sum_Ico (k : ℕ → ℤ) (a : ℕ) :
    ∀ c : ℕ, a ≤ c → |k c - k a| ≤ ∑ i ∈ Finset.Ico (a + 1) (c + 1), |k i - k (i - 1)| := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ c hac ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have h : |k (c + 1) - k a| ≤ |k (c + 1) - k c| + |k c - k a| := by
      have := abs_add_le (k (c + 1) - k c) (k c - k a)
      simpa using this
    simp only [Nat.add_sub_cancel]
    linarith

/-- The recorded-sites cost, with cost `|k 0|` for the first block and the increment of `k`
between consecutive recorded rows for the others, is at most the variation of `k` up to the last
recorded row. -/
theorem sum_block_le (b : ℕ) (k : ℕ → ℤ) :
    ∀ m : ℕ, (∑ v ∈ Finset.range (m + 1),
        (if v = 0 then |k 0| else |k (v * b) - k ((v - 1) * b)|)) ≤
      |k 0| + ∑ i ∈ Finset.Ico 1 (m * b + 1), |k i - k (i - 1)| := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hmb : m * b ≤ (m + 1) * b := Nat.mul_le_mul_right b (by omega)
    have h1 := abs_sub_le_sum_Ico k (m * b) ((m + 1) * b) hmb
    have h2 := Finset.sum_Ico_consecutive (fun i => |k i - k (i - 1)|)
      (m := 1) (n := m * b + 1) (k := (m + 1) * b + 1) (by omega) (by omega)
    linarith

end AhlbergHoffman.Strict.Improvement.RowRecordedTravelAux
