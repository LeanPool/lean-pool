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

public import LeanPool.ShortBinaryCodes.Min31ProjectDefs
public import LeanPool.ShortBinaryCodes.LowDualMult
public import LeanPool.ShortBinaryCodes.LowDualSpan
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An integer necessary condition for a functional to vanish on the light words. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
open Finset
noncomputable section

variable {n : ℕ} (C : Space n)

open scoped Classical in
/-- Number of ordered pairs of columns with the specified sum, including equal indices. -/
def orderedCount (f : Form C) : ℤ :=
  ((univ.filter fun p : Fin n × Fin n => coord C p.1 + coord C p.2 = f).card : ℤ)

open scoped Classical in
private theorem wave_coeff [Fintype C] {I : Type} [Fintype I] (A : I → Form C)
    (f : Form C) :
    (∑ x : C, (∑ i : I, sign (A i x)) * sign (f x)) =
    (Fintype.card C : ℤ) * ((univ.filter fun i => A i = f).card : ℤ) := by
  have orth (b : Form C) :
      ∑ x : C, sign (b x) * sign (f x) = if b = f then (Fintype.card C : ℤ) else 0 := by
    have e : (∀ x, (b+f).toAddMonoidHom x = 0) ↔ b = f := by
      constructor
      · intro h
        exact LinearMap.ext fun x =>
          (by decide : ∀ u v : ZMod 2, u+v = 0 → u = v) _ _ (h x)
      · rintro rfl x
        exact (by decide : ∀ u : ZMod 2, u+u = 0) _
    have r := orthogonal (b+f).toAddMonoidHom
    simp only [e] at r
    simp only [← sign_add]
    exact r
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [orth]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

open scoped Classical in
private theorem first_row [Fintype C] (f : Form C) :
    (∑ x : C, F C x * sign (f x)) = (Fintype.card C : ℤ) * mult C f :=
  wave_coeff C (coord C) f

open scoped Classical in
private theorem second_row [Fintype C] (f : Form C) :
    (∑ x : C, (F C x)^2 * sign (f x)) = (Fintype.card C : ℤ) * orderedCount C f := by
  let A (p : Fin n × Fin n) := coord C p.1 + coord C p.2
  have e (x : C) : (F C x)^2 = ∑ p, sign (A p x) := by
    simp only [F,sq,Fintype.sum_prod_type,A,LinearMap.add_apply,sign_add,← mul_sum,← sum_mul]
    rfl
  simp_rw [e]
  exact wave_coeff C A f

open scoped Classical in
theorem slice_bound (f : Form C) (h : Kills C f) (b : ℤ)
    (wide : ∀ x : C, 2 * (wt x.val : ℤ) ≤ n + b) :
    orderedCount C 0 - orderedCount C f ≤ b * (mult C f - mult C 0) := by
  let _ : Fintype C := Fintype.ofFinite C
  have point (x : C) :
      (F C x)^2 * sign ((0 : Form C) x) - (F C x)^2 * sign (f x) ≤
        b * (F C x * sign (f x) - F C x * sign ((0 : Form C) x)) := by
    rw [LinearMap.zero_apply, show sign 0 = 1 by rfl]
    by_cases hh : f x = 0
    · simp [hh,sign]
    have lo : 0 ≤ F C x + b := by rw [F_eq]; linarith [wide x]
    have hi : F C x ≤ 0 := by
      have nh : ¬2 * wt x.val < n := fun hx => hh (h x hx)
      rw [F_eq]; omega
    rw [show sign (f x) = -1 by simp [sign,hh]]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hi lo]
  have bound := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,first_row,first_row,second_row,
    second_row,← mul_sub,← mul_sub,mul_left_comm b] at bound
  exact le_of_mul_le_mul_left bound (by exact_mod_cast Fintype.card_pos)

end
end LeanPool.ShortBinaryCodes.General.LowDual
