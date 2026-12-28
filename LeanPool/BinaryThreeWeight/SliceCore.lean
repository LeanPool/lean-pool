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

public import LeanPool.BinaryThreeWeight.Radical
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A dimension-free obstruction to affine restrictions on every translate
of a fixed 3-space. Only the final bound uses the length-48 parameters. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Flats
open Finset Bias

variable {G : Type} [AddCommGroup G] {g : G → ℤ}

/-- Translation by `q` preserves the multiplicative difference in direction `p`. -/
def Commuting (g : G → ℤ) (p q : G) := ∀ x, diff g p (x+q) = diff g p x

/-- The sum over the eight subset sums of `u`, `p` and `r`, counted with multiplicity. -/
def cube (u p r : G) (f : G → ℤ) :=
  f 0 + f u + f p + f (p+u) + f r + f (r+u) + f (r+p) + f (r+p+u)

private theorem absorb (s : IsSign g) (x v : G) : g x * diff g v x = g (x+v) := by
  rw [diff,← mul_assoc]
  rcases s x with h | h <;> simp [h]

theorem cube_value (s : IsSign g) {u p r : G}
    (a : Commuting g u p) (b : Commuting g u r) (d : Commuting g p r) (x : G) :
    cube u p r (fun h => g (x+h)) =
      g x * (1 + diff g u x) * (1 + diff g p x) * (1 + diff g r x) := by
  have pair (y : G) : g y + g (y+u) = g y * (1 + diff g u y) := by
    rw [mul_add,mul_one,absorb s]
  simp only [cube,add_zero,← add_assoc]
  rw [add_assoc (g x + _) (g (x+p)) _, add_assoc (_ + _) (g (x+r)) _,
    add_assoc (_ + _) (g (x+r+p)) _]
  rw [pair,pair,pair,pair,a x,b x,a (x+r),b x]
  rw [← absorb s (x+r) p,d x,← absorb s x p,← absorb s x r]
  ring

variable [Fintype G]

open scoped Classical in
theorem cube_bound (s : IsSign g) {u p r : G}
    (a : Commuting g u p) (b : Commuting g u r) (d : Commuting g p r) :
    -8 * ∑ x, g x ≤ cube u p r (ac g) := by
  have point (x : G) :
      -cube u p r (fun h => g (x+h)) ≤ cube u p r (fun h => diff g h x) := by
    have e : cube u p r (fun h => diff g h x) =
        g x * cube u p r (fun h => g (x+h)) := by simp only [cube,diff,mul_add]
    rw [e,cube_value s a b d]
    have pos (v : G) : 0 ≤ 1 + diff g v x := by
      rcases s.diff_sign v x with h|h <;> omega
    rcases s x with h|h
    · rw [h,one_mul,one_mul]
      exact neg_le_self (mul_nonneg (mul_nonneg (pos u) (pos p)) (pos r))
    · simp only [h,neg_one_mul,le_refl]
  have shift (v : G) : ∑ x, g (x+v) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight v) _
  have e := sum_le_sum (s := univ) fun x _ => point x
  simp only [sum_neg_distrib,cube,sum_add_distrib,shift] at e
  unfold cube
  exact le_trans (by ring_nf; exact le_rfl) e

open scoped Classical in
/-- All seven nonempty subset sums of the three elements are nonzero. -/
def Independent (u p r : G) :=
  u ≠ 0 ∧ p ≠ 0 ∧ p+u ≠ 0 ∧ r ≠ 0 ∧ r+u ≠ 0 ∧ r+p ≠ 0 ∧ r+p+u ≠ 0

open scoped Classical in
theorem large_of_flat {f : V → ℤ} (s : IsSign f) (total : ∑ x, f x = -184)
    {u p r : V} (i : Independent u p r) (a : Commuting f u p)
    (b : Commuting f u r) (d : Commuting f p r) :
    ∃ v : V, v ≠ 0 ∧ 128 < ac f v := by
  have z : ac f 0 = 512 := by
    have one (x : V) : diff f 0 x = 1 := by
      rcases s x with e|e <;> simp [diff,e]
    norm_num [ac,one,card]
  have e := cube_bound s a b d
  rw [total,cube,z] at e
  by_contra! h
  obtain ⟨hu,hp,hpu,hr,hru,hrp,hrpu⟩ := i
  have := h _ hu
  have := h _ hp
  have := h _ hpu
  have := h _ hr
  have := h _ hru
  have := h _ hrp
  have := h _ hrpu
  omega

end LeanPool.BinaryThreeWeight.Unrestricted.Flats
