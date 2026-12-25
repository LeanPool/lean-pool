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

public import LeanPool.Distance42.FlatMoments
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Large weights bound the number of words of weight 28

Restrict a weight-28 word to the zero coordinates of a word of weight at least 32.
If there are two different weight-28 words, the high weight is exactly 32.
The zero sets of the restrictions are disjoint pairs in the ten residual positions.
No divisibility or dimension hypothesis is used.
-/

@[expose] public section
namespace FlatGap
open Finset FlatMoments
noncomputable section
namespace HighSupport
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
  (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))

open scoped Classical in
/-- Positions where both messages evaluate to zero. -/
def zeros (u y : V) : Finset (Fin 42) :=
  univ.filter fun j => i j u = 0 ∧ i j y = 0

open scoped Classical in
theorem double (u y : V) :
    weight i y + weight i (y+u) + weight i u + 2 * (zeros i u y).card = 84 := by
  have bit : ∀ p q : ZMod 2, (if q ≠ 0 then 1 else 0 : ℕ) +
      (if q+p ≠ 0 then 1 else 0) + (if p ≠ 0 then 1 else 0) +
      2 * (if p = 0 ∧ q = 0 then 1 else 0) = 2 := by decide
  have total : 84 = ∑ _j : Fin 42, (2 : ℕ) := by simp
  rw [total]
  simp only [weight, zeros, card_filter, mul_sum, ← sum_add_distrib, map_add]
  exact sum_congr rfl fun j _ => bit (i j u) (i j y)

open scoped Classical in
theorem triple (u y z : V) :
    weight i (y+z) + weight i (y+z+u) + 4 * (zeros i u y ∩ zeros i u z).card =
    weight i u + 2 * (zeros i u y).card + 2 * (zeros i u z).card := by
  have bit : ∀ p q r : ZMod 2, (if q+r ≠ 0 then 1 else 0 : ℕ) +
      (if q+r+p ≠ 0 then 1 else 0) +
      4 * (if (p = 0 ∧ q = 0) ∧ p = 0 ∧ r = 0 then 1 else 0) =
      (if p ≠ 0 then 1 else 0) + 2 * (if p = 0 ∧ q = 0 then 1 else 0) +
      2 * (if p = 0 ∧ r = 0 then 1 else 0) := by decide
  simp only [weight, zeros, inter_filter, inter_univ, filter_filter, card_filter,
    mul_sum, ← sum_add_distrib, map_add]
  exact sum_congr rfl fun j _ => bit (i j u) (i j y) (i j z)

private theorem self_add (x : V) : x+x = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

theorem eq_of_add_zero {x y : V} (h : x + y = 0) : x = y :=
  add_right_cancel (h.trans (self_add y).symm)

open scoped Classical in
theorem pair (hw : ∀ v, v ≠ 0 → 20 ≤ weight i v)
    (u : V) (hu : 32 ≤ weight i u) (y z : V) (hy : weight i y = 28)
    (hz : weight i z = 28) (ne : y ≠ z) :
    weight i u = 32 ∧ (zeros i u y).card = 2 ∧ Disjoint (zeros i u y) (zeros i u z) := by
  have yu := hw (y+u) (fun h => by rw [eq_of_add_zero h] at hy; omega)
  have zu := hw (z+u) (fun h => by rw [eq_of_add_zero h] at hz; omega)
  have dy := double i u y
  have dz := double i u z
  have yz := hw (y+z) (fun h => ne (eq_of_add_zero h))
  have yzu : 20 ≤ weight i (y+z+u) := by
    apply hw
    intro h
    have e : y+u = z := by rw [← eq_of_add_zero h, ← add_assoc, self_add, zero_add]
    rw [e] at dy
    omega
  have tri := triple i u y z
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  omega

end HighSupport

open scoped Classical in
open HighSupport in
/-- In length 42 with minimum distance at least 20, a word of weight at least 32
forces at most five codewords of weight 28. -/
theorem high_weight_bound {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (hw : ∀ v, v ≠ 0 → 20 ≤ weight i v) (u : V) (hu : 32 ≤ weight i u) :
    count i 28 ≤ 5 := by
  let B := univ.filter fun y => weight i y = 28
  change B.card ≤ 5
  by_cases small : B.card ≤ 1
  · omega
  have each (y : V) (hy : y ∈ B) : (zeros i u y).card = 2 := by
    obtain ⟨z,hz,hne⟩ := exists_mem_ne (lt_of_not_ge small) y
    exact (pair i hw u hu y z (mem_filter.mp hy).2 (mem_filter.mp hz).2 hne.symm).2.1
  have disj : (B : Set V).PairwiseDisjoint (zeros i u) := by
    intro y hy z hz hne
    exact (pair i hw u hu y z (mem_filter.mp hy).2 (mem_filter.mp hz).2 hne).2.2
  have sub : B.biUnion (zeros i u) ⊆ univ.filter (fun j => i j u = 0) := by
    intro j hj
    obtain ⟨y,_,h⟩ := mem_biUnion.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have bound := card_le_card sub
  rw [card_biUnion disj, sum_congr rfl each, sum_const, smul_eq_mul] at bound
  have total := card_filter_add_card_filter_not (s := univ) (fun j => i j u = 0)
  rw [card_univ, Fintype.card_fin] at total
  change _ + weight i u = 42 at total
  omega

end
end FlatGap
