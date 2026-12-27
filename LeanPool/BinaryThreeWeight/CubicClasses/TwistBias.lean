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

public import LeanPool.BinaryThreeWeight.CubicClasses.CubeParity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Quadratic twists preserve a six-variable cubic sign sum modulo eight. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Twist
open Finset Bias

open scoped Classical in
/-- Encode the signs 1 and −1 as the integers 0 and 1. -/
def neg (a : ℤ) : ℤ := if a = 1 then 0 else 1

/-- The exponent of a sign as an element of the two-element field. -/
def expn (a : ℤ) : Bit := (neg a : ℤ)

variable {G : Type} [AddCommGroup G]

theorem d_exp {f : G → ℤ} (s : IsSign f) (u : G) :
    delta u (fun x => expn (f x)) = fun x => expn (diff f u x) := by
  funext x
  rcases s x with a|a <;> rcases s (x+u) with b|b <;>
    simp only [delta,diff,a,b] <;> decide

theorem quadratic {f : G → ℤ} (s : IsSign f) (h : IsQuad f) :
    Van 3 (fun x => expn (f x)) := by
  intro u
  rw [d_exp s u]
  intro v
  rw [d_exp (s.diff_sign u) v]
  obtain ⟨χ,t,add,e⟩ := h u
  have k (x : G) : diff (diff f u) v x = χ v := by
    rw [diff,e x,e (x+v),add]
    rcases s.diff_sign u 0 with a|a <;> rcases t x with b|b <;>
      rw [a,b] <;> ring
  intro w x
  simp only [delta,k]
  exact (by decide : ∀ a : Bit, a+a=0) _

theorem cubic {f : G → ℤ} (s : IsSign f) (h : ∀ u, IsQuad (diff f u)) :
    Van 4 (fun x => expn (f x)) := by
  intro u
  rw [d_exp s u]
  exact quadratic (s.diff_sign u) (h u)

open scoped Classical in
theorem bias {f q : Six → ℤ}
    (s : IsSign f) (h : ∀ u, IsQuad (diff f u)) (t : IsSign q) (k : IsQuad q) :
    (8 : ℤ) ∣ (∑ x, f x * q x) - ∑ x, f x := by
  have z := vanish_sum (n := 6) (vprod (cubic s h) (quadratic t k))
  have two : (2 : ℤ) ∣ ∑ x, neg (f x) * neg (q x) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    simp only [Int.cast_sum,Int.cast_mul]
    exact z
  have card : Fintype.card Six = 64 := by
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
    decide
  have dv := k.square_dvd
  rw [card] at dv
  have a := root8 (dvd_trans (by decide : (32:ℤ) ∣ (64 : ℕ)) dv)
  have e (x : Six) :
      f x * q x = f x + q x - 1 + 4 * (neg (f x) * neg (q x)) := by
    rcases s x with b|b <;> rcases t x with c|c <;> rw [b,c] <;> decide
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,
    card_univ,card,nsmul_eq_mul]
  omega

open scoped Classical in
theorem congruent {f g : Six → ℤ}
    (s : IsSign f) (h : ∀ u, IsQuad (diff f u)) (t : IsSign g)
    (q : IsQuad (fun x => f x * g x)) : (8 : ℤ) ∣ (∑ x, g x) - ∑ x, f x := by
  have sg : IsSign (fun x => f x*g x) := by
    intro x
    rcases s x with a|a <;> rcases t x with b|b <;> simp [a,b]
  have z := bias s h sg q
  have e (x : Six) : f x * (f x * g x) = g x := by
    rcases s x with a|a <;> simp [a]
  simpa only [e] using z

end LeanPool.BinaryThreeWeight.Unrestricted.Twist
