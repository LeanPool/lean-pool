/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Universal
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A packing bound on the seven zero positions of words of weight 24.
Each word of weight 14 represented by their sum accounts for at least two
ordered pairs. The argument does not require a dimension or parity hypothesis. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Base31
open Finset

namespace Packing
variable {C : Space 31}

open scoped Classical in
/-- Integer indicator that the chosen coordinate of a word vanishes. -/
private def blank (y : C) (i : Fin 31) : ℕ :=
  if y.val i = 0 then 1 else 0

private theorem twice (y : C) : y + y = 0 := by
  apply Subtype.ext
  funext i
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (y.val i)

open scoped Classical in
private theorem seven (y : C) (hy : wt y.val = 24) :
    ∑ i : Fin 31, blank y i = 7 := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => y.val i = 0)
  rw [card_univ, Fintype.card_fin] at h
  change (univ.filter fun i => y.val i = 0).card + wt y.val = 31 at h
  unfold blank
  rw [← card_filter]
  omega

open scoped Classical in
/-- Common zero positions count half the shortfall of the distance from 14. -/
private theorem common (y z : C) (hy : wt y.val = 24) (hz : wt z.val = 24) :
    wt (y + z).val + 2 * ∑ i : Fin 31, blank y i * blank z i = 14 := by
  have h : wt y.val + wt z.val + wt (y + z).val +
      2 * ∑ i : Fin 31, blank y i * blank z i = ∑ _i : Fin 31, 2 := by
    simp only [wt, card_filter, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact (by decide : ∀ a b : ZMod 2,
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
        (if a + b ≠ 0 then 1 else 0) +
        2 * ((if a = 0 then 1 else 0) * (if b = 0 then 1 else 0)) = 2) (y.val i) (z.val i)
  rw [hy, hz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  omega

open scoped Classical in
private theorem pair_bound (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (y z : C) (hy : wt y.val = 24) (hz : wt z.val = 24) :
    (if wt (y + z).val = 14 then 1 else 0) + (∑ i : Fin 31, blank y i * blank z i)
      ≤ 1 + (if y = z then 6 else 0) := by
  have h := common y z hy hz
  by_cases e : y = z
  · subst z
    rw [twice, show wt (0 : C).val = 0 by simp [wt]] at h ⊢
    rw [ite_eq_right (show ¬ (0 : ℕ) = 14 by decide), ite_eq_left rfl, zero_add]
    omega
  · have ne : y + z ≠ 0 := fun h0 => e (add_left_cancel ((twice y).trans h0.symm))
    have lo := hd (y + z) ne
    split_ifs <;> omega

open scoped Classical in
private theorem count_pairs (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (A : Finset C) (hw : ∀ y ∈ A, wt y.val = 24) :
    ((A ×ˢ A).filter fun p => wt (p.1 + p.2).val = 14).card +
      (∑ i : Fin 31, (∑ y ∈ A, blank y i)^2) ≤ A.card^2 + 6 * A.card := by
  have incidence : (∑ i : Fin 31, (∑ y ∈ A, blank y i)^2) =
      ∑ p ∈ A ×ˢ A, ∑ i : Fin 31, blank p.1 i * blank p.2 i := by
    symm
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_product, sq, sum_mul]
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
  have rhs : (∑ p ∈ A ×ˢ A, (1 + (if p.1 = p.2 then 6 else 0) : ℕ)) =
      A.card^2 + 6 * A.card := by
    rw [sum_product]
    have row (y : C) (hy : y ∈ A) :
        (∑ z ∈ A, (1 + (if y = z then 6 else 0) : ℕ)) = A.card + 6 := by
      rw [sum_add_distrib, sum_ite_eq, ite_eq_left hy]
      simp
    rw [sum_const_nat row]
    ring
  rw [card_filter, incidence, ← sum_add_distrib, ← rhs]
  apply sum_le_sum
  intro p hp
  obtain ⟨hy,hz⟩ := mem_product.mp hp
  exact pair_bound hd _ _ (hw _ hy) (hw _ hz)

open scoped Classical in
/-- Pair reversal gives two distinct members of each nonempty sum fiber. -/
private theorem two_orders (A T : Finset C)
    (hT : ∀ x ∈ T, wt x.val = 14 ∧ ∃ y ∈ A, y + x ∈ A) :
    2 * T.card ≤ ((A ×ˢ A).filter fun p => wt (p.1 + p.2).val = 14).card := by
  let P := (A ×ˢ A).filter fun p => wt (p.1 + p.2).val = 14
  let f := fun p : C × C => p.1 + p.2
  have low (x : C) (hx : x ∈ T) : 2 ≤ (P.filter fun p => f p = x).card := by
    obtain ⟨w,y,hy,hz⟩ := hT x hx
    have a : y + (y + x) = x := by rw [← add_assoc, twice, zero_add]
    have b : (y + x) + y = x := (add_comm _ _).trans a
    have neq : (y,y+x) ≠ (y+x,y) := by
      intro he
      have h : y = y + x := congrArg Prod.fst he
      have zero : x = 0 := a.symm.trans (by rw [← h, twice])
      rw [zero] at w
      simp [wt] at w
    have sub : ({(y,y+x),(y+x,y)} : Finset (C × C)) ⊆ P.filter fun p => f p = x := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,by rw [a,w]⟩,a⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hz,hy⟩,by rw [b,w]⟩,b⟩
    exact (card_pair neq).symm.trans_le (card_le_card sub)
  calc
    2 * T.card = ∑ _x ∈ T, 2 := by simp [mul_comm]
    _ ≤ ∑ x ∈ T, (P.filter fun p => f p = x).card := sum_le_sum low
    _ ≤ P.card := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _

private theorem final_bound (t p u : ℕ) (pairs : 2 * t + u ≤ p ^ 2 + 6 * p)
    (cs : (p * 7) ^ 2 ≤ 31 * u) : t ≤ 7 := by
  have a : 2 * (t : ℤ) + u ≤ (p : ℤ)^2 + 6 * p := by exact_mod_cast pairs
  have b : ((p : ℤ) * 7)^2 ≤ 31 * (u : ℤ) := by exact_mod_cast cs
  have h : 124 * (t : ℤ) ≤ 961 := by
    nlinarith only [a, b, sq_nonneg (6 * (p : ℤ) - 31)]
  omega

open scoped Classical in
private theorem pack (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (A T : Finset C) (hw : ∀ y ∈ A, wt y.val = 24)
    (hT : ∀ x ∈ T, wt x.val = 14 ∧ ∃ y ∈ A, y + x ∈ A) :
    T.card ≤ 7 := by
  let r (i : Fin 31) := ∑ y ∈ A, blank y i
  have total : ∑ i, r i = A.card * 7 := by
    unfold r
    rw [sum_comm]
    exact sum_const_nat fun y hy => seven y (hw y hy)
  have cs : (A.card * 7)^2 ≤ 31 * ∑ i, (r i)^2 := by
    simpa [total] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 31 => (1 : ℕ)) r
  refine final_bound T.card A.card _ ?_ cs
  exact le_trans (Nat.add_le_add_right (two_orders A T hT) _) (count_pairs hd A hw)

end Packing

open scoped Classical in
/-- At most seven words of weight fourteen are sums of two words of weight
twenty-four in a binary length-31 code of minimum distance at least twelve. -/
theorem pairs24 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) [Fintype C] :
    (Finset.univ.filter fun x : C => wt x.val = 14 ∧
      ∃ y : C, wt y.val = 24 ∧ wt (y+x).val = 24).card ≤ 7 := by
  let A := univ.filter fun y : C => wt y.val = 24
  refine Packing.pack hd A _ (fun y h => (mem_filter.mp h).2) ?_
  intro x hx
  obtain ⟨w,y,hy,hz⟩ := (mem_filter.mp hx).2
  exact ⟨w,y,mem_filter.mpr ⟨mem_univ _,hy⟩,mem_filter.mpr ⟨mem_univ _,hz⟩⟩

end LeanPool.ShortBinaryCodes.General.Base31
