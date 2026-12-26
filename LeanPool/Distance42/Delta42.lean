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

public import LeanPool.Distance42.AutoSupport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic

/-! Double counting for length 42 with minimum nonzero weight at least 20.
Columns may be repeated or zero. -/

@[expose] public section
namespace FlatGap

open Finset FlatMoments

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

open scoped Classical in
/-- Translation by a vector outside the kernel interchanges the two fibres. -/
theorem linear_support (hd : Fintype.card V = 64)
    (a : V →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) :
    (univ.filter fun x => a x ≠ 0).card = 32 := by
  obtain ⟨u, hu⟩ := Classical.not_forall.mp (show ¬∀ v, a v = 0 from
    fun h => ha (LinearMap.ext h))
  have shift := Equiv.sum_comp (Equiv.addRight u) (fun x => (if a x ≠ 0 then 1 else 0 : ℕ))
  change (∑ x, if a (x + u) ≠ 0 then 1 else 0) = ∑ x, if a x ≠ 0 then 1 else 0 at shift
  have pair (x : V) :
      (if a (x + u) ≠ 0 then 1 else 0 : ℕ) + (if a x ≠ 0 then 1 else 0) = 1 := by
    rw [map_add]
    exact (by decide : ∀ p q : ZMod 2, q ≠ 0 →
      (if p + q ≠ 0 then 1 else 0 : ℕ) + (if p ≠ 0 then 1 else 0) = 1) _ _ hu
  have h := sum_congr (s₁ := univ) rfl (fun x _ => pair x)
  rw [sum_add_distrib, shift, ← card_filter] at h
  simp only [sum_const, card_univ, hd, nsmul_eq_mul, Nat.cast_id] at h
  omega

open scoped Classical in
private theorem support_cases (hd : Fintype.card V = 64) (a : V →ₗ[ZMod 2] ZMod 2) :
    (univ.filter fun x => a x ≠ 0).card = 0 ∨ (univ.filter fun x => a x ≠ 0).card = 32 := by
  by_cases ha : a = 0
  · left
    simp [ha]
  · exact Or.inr (linear_support hd a ha)

open scoped Classical in
/-- The support of the sum is the symmetric difference of the two supports. -/
theorem linear_joint (hd : Fintype.card V = 64) (a b : V →ₗ[ZMod 2] ZMod 2) :
    8 ∣ (univ.filter fun x => a x ≠ 0 ∧ b x ≠ 0).card := by
  have pair (x : V) :
      (if a x ≠ 0 then 1 else 0 : ℕ) + (if b x ≠ 0 then 1 else 0) =
      (if (a + b) x ≠ 0 then 1 else 0) + 2 * (if a x ≠ 0 ∧ b x ≠ 0 then 1 else 0) := by
    exact (by decide : ∀ p q : ZMod 2,
      (if p ≠ 0 then 1 else 0 : ℕ) + (if q ≠ 0 then 1 else 0) =
      (if p + q ≠ 0 then 1 else 0) + 2 * (if p ≠ 0 ∧ q ≠ 0 then 1 else 0)) (a x) (b x)
  have h := sum_congr (s₁ := univ) rfl (fun x _ => pair x)
  simp only [sum_add_distrib, ← mul_sum, ← card_filter] at h
  have ca := support_cases hd a
  have cb := support_cases hd b
  have cab := support_cases hd (a + b)
  omega

variable (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (hd : Fintype.card V = 64)
  (hw : ∀ v, v ≠ 0 → 20 ≤ weight i v)

open scoped Classical in
include hd hw in
/-- The zero message contributes no excess. Each zero column costs 32. -/
theorem excess_total :
    (∑ x, (weight i x - 20 : ℕ)) + 32 * (univ.filter fun j => i j = 0).card = 84 := by
  have row (x : V) : weight i x - 20 + 20 = weight i x + (if x = 0 then 20 else 0) := by
    by_cases h : x = 0
    · simp [h, weight]
    · rw [Nat.sub_add_cancel (hw x h), ite_eq_right h, add_zero]
  have rows := sum_congr (s₁ := univ) rfl (fun x _ => row x)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, hd,
    nsmul_eq_mul, Nat.cast_id] at rows
  have column (j : Fin 42) :
      (univ.filter fun x => i j x ≠ 0).card + (if i j = 0 then 32 else 0) = 32 := by
    by_cases h : i j = 0
    · simp [h]
    · rw [linear_support hd (i j) h, ite_eq_right h, add_zero]
  have cols := sum_congr (s₁ := univ) rfl (fun j _ => column j)
  simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at cols
  have eq : (∑ x, weight i x) = ∑ j, (univ.filter fun x => i j x ≠ 0).card := by
    simp only [weight, card_filter]
    rw [sum_comm]
  omega

open scoped Classical in
include hd hw in
/-- On a nonzero fibre every row has weight at least 20. -/
theorem excess_slice (a : V →ₗ[ZMod 2] ZMod 2) :
    8 ∣ (∑ x, if a x ≠ 0 then (weight i x - 20 : ℕ) else 0) := by
  rw [← sum_filter]
  let S := univ.filter fun x => a x ≠ 0
  have col : 8 ∣ ∑ x ∈ S, weight i x := by
    simp only [weight, card_filter]
    rw [sum_comm]
    apply dvd_sum
    intro j _
    rw [← card_filter]
    simpa only [S, filter_filter] using linear_joint hd a (i j)
  have row (x : V) (hx : x ∈ S) : weight i x - 20 + 20 = weight i x := by
    have ne : x ≠ 0 := fun e => (mem_filter.mp hx).2 (by rw [e, map_zero])
    exact Nat.sub_add_cancel (hw x ne)
  have rows := sum_congr (s₁ := S) rfl row
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at rows
  have c : S.card = 0 ∨ S.card = 32 := support_cases hd a
  change 8 ∣ S.sum (weight i) at col
  change 8 ∣ ∑ x ∈ S, (weight i x - 20 : ℕ)
  omega

end FlatGap
