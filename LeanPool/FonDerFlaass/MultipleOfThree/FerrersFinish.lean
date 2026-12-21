/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import LeanPool.FonDerFlaass.MultipleOfThree.FerrersBasic

/-! # Ferrers Finish -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf
variable {V : Type}

open scoped Classical in
theorem ferrers_sum_squares (r : ℕ) :
    6 * (∑ j ∈ range r, (j : ℤ) ^ 2) = (r : ℤ) * (r - 1) * (2 * r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [ih, show ((r : ℤ) + 1) * ((r + 1) - 1) * (2 * (r + 1) - 1) =
      (r : ℤ) * (r - 1) * (2 * r - 1) + 6 * (r : ℤ) ^ 2 by ring]

open scoped Classical in
theorem ferrers_finish (G : V → V → Prop) (A B : Finset V) (r : ℕ)
    (hb : arcs G B = 0)
    (h : (∑ j ∈ range r, (j : ℤ) ^ 2) - ((r : ℤ) - 1) * (arcs G A + miss G A B) ≤
      ∑ j ∈ range r, fT G (A ∪ B) j) :
    3 * qsum G (A ∪ B) r ≥ (r : ℤ) * (r - 1) * (2 * r - 1) - 6 * (r - 1) * err G A B := by
  have hs := ferrers_sum_squares r
  unfold err
  rw [hb, add_zero, ferrers_qsum_integral]
  linarith only [hs, h]


open scoped Classical in
/-- The vertices whose index is below the prefix boundary. -/
def fPrefix (A : Finset V) (idx : V → ℕ) (j : ℕ) : Finset V :=
  A.filter fun a => idx a < j

open scoped Classical in
theorem ferrers_prefix_sum (A : Finset V) (idx : V → ℕ) (r : ℕ) (f : ℕ → V → ℤ) :
    (∑ j ∈ range r, ∑ a ∈ fPrefix A idx j, f j a) =
      ∑ a ∈ A, ∑ j ∈ Ico (idx a + 1) r, f j a := by
  unfold fPrefix
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have hh : (range r).filter (fun j => idx a < j) = Ico (idx a + 1) r := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [← hh, sum_filter]

open scoped Classical in
theorem ferrers_prefix_constant (A : Finset V) (idx : V → ℕ) (r : ℕ) (f : V → ℤ) :
    (∑ j ∈ range r, ∑ a ∈ fPrefix A idx j, f a) =
      ∑ a ∈ A, ((r - 1 - idx a: ℕ): ℤ) * f a := by
  rw [ferrers_prefix_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
  congr 2
  omega

open scoped Classical in
theorem ferrers_sum_cut (G : V → V → Prop) (A B : Finset V) (idx : V → ℕ) (r : ℕ)
    (ho : oriented G) (hd : Disjoint A B) (hB : ∀ b ∈ B, deg G B b = 0)
    (hcard : ∀ j < r, (fPrefix A idx j).card = j) :
    (∑ j ∈ range r, (j : ℤ) ^ 2) -
      (∑ j ∈ range r, ∑ b ∈ B,
        min (fIn G (fPrefix A idx j) b) (deg G (A\fPrefix A idx j) b)) +
      (∑ a ∈ A, ((r - 1 - idx a: ℕ): ℤ) * fMiss G B a) +
      (∑ a ∈ A, ∑ j ∈ Ico (idx a + 1) r, fdef (deg G B a) j) -
      (∑ a ∈ A, ∑ j ∈ Ico (idx a + 1) r, fInternalLoss j (deg G B a) (deg G A a).toNat)
    ≤ ∑ j ∈ range r, fT G (A ∪ B) j := by
  have hh := sum_le_sum (s := range r) (fun j hj =>
    ferrers_cut G ho A B (fPrefix A idx j) (filter_subset _ _) hd (j : ℤ)
      (by rw [hcard j (mem_range.mp hj)]) hB)
  simp only [sum_add_distrib, sum_sub_distrib, ferrers_prefix_sum] at hh
  have hm := ferrers_prefix_constant A idx r (fMiss G B)
  rw [ferrers_prefix_sum] at hm
  rw [hm] at hh
  exact hh

end Fdf
