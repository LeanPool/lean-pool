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

public import LeanPool.BinaryThreeWeight.CodeSpec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A character moment computes the number of ordered dual triples from the
length, dimension, full support and allowed weights alone. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight
open Finset

open scoped Classical in
private def sign (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

private theorem sign_add : ∀ u v : ZMod 2, sign (u + v) = sign u * sign v := by decide

open scoped Classical in
private theorem orthogonal {G : Type*} [AddCommGroup G] [Fintype G] (f : G →+ ZMod 2) :
    ∑ x, sign (f x) = if ∀ x, f x = 0 then (Fintype.card G : ℤ) else 0 := by
  classical
  split_ifs with h
  · simp [h, sign]
  · obtain ⟨u, hu⟩ := Classical.not_forall.mp h
    have perm := Equiv.sum_comp (Equiv.addRight u) (fun x => sign (f x))
    have neg (x : G) : sign (f (x+u)) = -sign (f x) := by
      rw [map_add, sign_add, show sign (f u) = -1 by simp [sign, hu]]
      ring
    change (∑ x, sign (f (x + u))) = ∑ x, sign (f x) at perm
    simp only [neg, Finset.sum_neg_distrib] at perm
    omega

private def ev (C : Code) (i : Position) : C →+ ZMod 2 where
  toFun x := x.val i
  map_zero' := rfl
  map_add' _ _ := rfl

open scoped Classical in
private def signedWeight (w : Word) : ℤ := ∑ i, sign (w i)

open scoped Classical in
private theorem signed_eq (w : Word) : signedWeight w = 48 - 2 * (weight w : ℤ) := by
  have bit (i : Position) : sign (w i) = 1 - (if w i ≠ 0 then 2 else 0 : ℤ) := by
    by_cases h : w i = 0 <;> simp [sign, h]
  simp only [signedWeight, bit, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, weight,
    hammingNorm]
  ring

open scoped Classical in
private theorem first_moment (C : Code) [Fintype C] (hs : FullSupport C) :
    ∑ x : C, signedWeight x.val = 0 := by
  unfold signedWeight
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have ⟨x, hx⟩ := hs i
  have h : ¬ ∀ w, ev C i w = 0 := fun e => hx (e x)
  simpa [ev, h] using (orthogonal (ev C i)).trans (ite_eq_right h)

open scoped Classical in
private theorem third_moment (C : Code) [Fintype C] (hs : FullSupport C) (hw : AllowedWeights C) :
    ∑ x : C, (signedWeight x.val)^3 = 107520 := by
  have cube (x : C) : (signedWeight x.val)^3 =
      64 * signedWeight x.val + (if x = 0 then 107520 else 0) := by
    by_cases h : x = 0
    · subst x; simp [signed_eq, weight, hammingNorm]
    · rw [ite_eq_right h, signed_eq]
      rcases hw x h with h | h | h <;> norm_num [h]
  simp_rw [cube]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, first_moment C hs]
  simp

open scoped Classical in
private theorem triple_character (C : Code) [Fintype C] (i j k : Position) :
    (∑ x : C, sign (x.val i) * sign (x.val j) * sign (x.val k)) =
      (Fintype.card C : ℤ) * indicator C i j k := by
  let f := ev C i + ev C j + ev C k
  have hh := orthogonal f
  have factors (x : C) : sign (f x) = sign (x.val i) * sign (x.val j) * sign (x.val k) := by
    change sign (x.val i + x.val j + x.val k) = _
    simp only [sign_add]
  simp_rw [← factors]
  rw [hh]
  by_cases h : Triple C i j k
  · have hf : ∀ x, f x = 0 := h
    rw [ite_eq_left hf]
    simp [indicator, h]
  · have hf : ¬ ∀ x, f x = 0 := h
    rw [ite_eq_right hf]
    simp [indicator, h]

open scoped Classical in
/-- The ordered triples satisfying the dual parity check have cardinality 210. -/
theorem ordered_triples (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hs : FullSupport C) (hw : AllowedWeights C) : ∑ k, pairCount C k = 210 := by
  classical
  let : Fintype C := Fintype.ofFinite C
  have card : Fintype.card C = 512 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  have hc (x : C) : (signedWeight x.val)^3 =
      ∑ k, ∑ i, ∑ j, sign (x.val i) * sign (x.val j) * sign (x.val k) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, signedWeight]
    ring
  have hm := third_moment C hs hw
  simp_rw [hc] at hm
  have reorder :
      (∑ x : C, ∑ k, ∑ i, ∑ j, sign (x.val i) * sign (x.val j) * sign (x.val k)) =
        ∑ k, ∑ i, ∑ j, ∑ x : C, sign (x.val i) * sign (x.val j) * sign (x.val k) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
  rw [reorder] at hm
  simp_rw [triple_character, card, ← Finset.mul_sum] at hm
  change (512 : ℤ) * (∑ k, pairCount C k) = 107520 at hm
  omega

end LeanPool.BinaryThreeWeight
