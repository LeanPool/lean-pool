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

/-!
# Weight modulo two and half-weight modulo two

Weight parity is the sum of all coordinate forms. On an even code, polarizing the
parity of half the weight gives the binary inner product of the encoded words.
-/

@[expose] public section
namespace FlatGap
open Finset FlatMoments
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
  (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))

open scoped Classical in
theorem weight_parity :
    ∃ a : V →ₗ[ZMod 2] ZMod 2, ∀ x : V, (weight i x : ZMod 2) = a x := by
  refine ⟨∑ j, i j, fun x => ?_⟩
  rw [weight, card_filter, Nat.cast_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun j _ =>
    (by decide : ∀ z : ZMod 2, ((if z ≠ 0 then 1 else 0 : ℕ) : ZMod 2) = z) _

open scoped Classical in
theorem half_quadratic (he : ∀ x, 2 ∣ weight i x) :
    ∀ x : V, ∃ b : V →ₗ[ZMod 2] ZMod 2, ∀ y : V,
      ((weight i (x+y) / 2 : ℕ) : ZMod 2) = ((weight i x / 2 : ℕ) : ZMod 2) +
        ((weight i y / 2 : ℕ) : ZMod 2) + b y := by
  intro x
  refine ⟨∑ j, i j x • i j, fun y => ?_⟩
  let both := univ.filter fun j => i j x ≠ 0 ∧ i j y ≠ 0
  have distance : weight i (x+y) + 2 * both.card = weight i x + weight i y := by
    have bit : ∀ p q : ZMod 2, (if p+q ≠ 0 then 1 else 0 : ℕ) +
        2 * (if p ≠ 0 ∧ q ≠ 0 then 1 else 0) =
        (if p ≠ 0 then 1 else 0) + (if q ≠ 0 then 1 else 0) := by decide
    simp only [weight, both, card_filter, map_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => bit (i j x) (i j y)
  have half : weight i (x+y) / 2 + both.card = weight i x / 2 + weight i y / 2 := by
    have hx := he x
    have hy := he y
    have hxy := he (x+y)
    omega
  have polar : (both.card : ZMod 2) = (∑ j, i j x • i j) y := by
    rw [LinearMap.sum_apply]
    unfold both
    rw [card_filter, Nat.cast_sum]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun j _ =>
      (by decide : ∀ p q : ZMod 2,
        ((if p ≠ 0 ∧ q ≠ 0 then 1 else 0 : ℕ) : ZMod 2) = p*q) _ _
  have eq := congrArg (fun n : ℕ => (n : ZMod 2)) half
  simp only [Nat.cast_add] at eq
  rw [← polar, ← eq, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end
end FlatGap
