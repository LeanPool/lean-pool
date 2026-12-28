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

public import LeanPool.BinaryThreeWeight.CubicClasses.MixedShift
import Mathlib.Tactic.Ring

/-! A fibre formula for the sum of an arbitrary mixed quadratic twist. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight Finset

variable {X Y : Type} [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]

variable [Fintype X] [Fintype Y]

open scoped Classical in
theorem char_sum (l : X →ₗ[B] B) : (∑ x, bitSign (l x)) =
    if l = 0 then (Fintype.card X : ℤ) else 0 := by
  have e : l.toAddMonoidHom = 0 ↔ l = 0 := by
    constructor
    · intro h
      apply LinearMap.ext; intro x
      exact DFunLike.congr_fun h x
    · rintro rfl; rfl
  simpa only [e,LinearMap.toAddMonoidHom_coe] using SmallCubic.orth l.toAddMonoidHom

open scoped Classical in
theorem weighted_sum (l : X →ₗ[B] B) : (∑ x, pole x * bitSign (l x)) =
    2 - if l = 0 then (Fintype.card X : ℤ) else 0 := by
  have w (x : X) : pole x * bitSign (l x) = (if x=0 then 2 else 0) - bitSign (l x) := by
    by_cases hx : x=0
    · simp [hx,pole,bitSign]
    · simp [hx,pole]
  simp only [w,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,char_sum]

omit [Fintype X] in
theorem binary_zero (u v : X →ₗ[B] B) : u+v=0 ↔ u=v := by
  constructor
  · intro e
    have t := congrArg (· + v) e
    rwa [add_assoc,twice,add_zero,zero_add] at t
  · rintro rfl; exact twice _

open scoped Classical in
theorem fibre_sum (A : X →ₗ[B] (Y →ₗ[B] B)) (l : X →ₗ[B] B) (m : Y →ₗ[B] B) :
    (∑ x, ∑ y, pole x * pole y * bitSign (A x y + (l x + m y))) =
      4 - 2*(if l = 0 then (Fintype.card X : ℤ) else 0) -
      2*(if m = 0 then (Fintype.card Y : ℤ) else 0) +
      Fintype.card Y * ∑ x, if A x = m then bitSign (l x) else 0 := by
  let n : ℤ := Fintype.card Y
  have row (x : X) : (∑ y, pole x * pole y * bitSign (A x y + (l x + m y))) =
      2 * (pole x * bitSign (l x)) -
      n * ((if x=0 then (if m=0 then 2 else 0) else 0) - (if A x=m then bitSign (l x) else 0)) := by
    have e (y : Y) : pole x * pole y * bitSign (A x y + (l x + m y)) =
        (pole x * bitSign (l x)) * (pole y * bitSign ((A x+m) y)) := by
      simp only [LinearMap.add_apply,sign_mul]; ring
    simp only [e,← mul_sum,weighted_sum,binary_zero]
    by_cases z : x=0
    · subst x
      by_cases a : m=0
      · simp [pole,bitSign,a,n]
      · simp [pole,bitSign,a,Ne.symm a]
    · by_cases a : A x=m <;> simp [pole,z,a,n] <;> ring
  simp only [row,sum_sub_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true,weighted_sum,n]
  by_cases k : m=0 <;> simp only [k,ite_true,ite_false] <;> ring

omit [Fintype Y] in
open scoped Classical in
theorem fibre_bias (A : X →ₗ[B] (Y →ₗ[B] B)) (l : X →ₗ[B] B) (m : Y →ₗ[B] B)
    (v : X) (hv : A v = m) :
    (∑ x, if A x=m then bitSign (l x) else 0) =
      bitSign (l v) * (if LinearMap.ker A ≤ LinearMap.ker l then
        (Fintype.card (LinearMap.ker A) : ℤ) else 0) := by
  let K := LinearMap.ker A
  let t := l.comp K.subtype
  have t0 : t = 0 ↔ K ≤ LinearMap.ker l := by
    constructor
    · intro h x hx
      exact DFunLike.congr_fun h (⟨x,hx⟩ : K)
    intro h
    apply LinearMap.ext
    intro x
    exact h x.property
  have cut : (∑ x, if A x=0 then bitSign (l x) else 0) = ∑ z : K, bitSign (t z) := by
    rw [← sum_filter]
    symm
    refine sum_bij (fun z _ => z.val) (fun z _ => ?_) ?_ ?_ (fun z _ => rfl)
    · exact mem_filter.mpr ⟨mem_univ _,z.property⟩
    · intro a _ b _ e
      exact Subtype.ext e
    intro x hx
    exact ⟨⟨x,(mem_filter.mp hx).2⟩,mem_univ _,rfl⟩
  rw [char_sum,t0] at cut
  rw [← cut,mul_sum,← Equiv.sum_comp (Equiv.addRight v)
    (fun x => if A x=m then bitSign (l x) else 0)]
  apply sum_congr rfl
  intro x _
  simp only [Equiv.coe_addRight,map_add,hv,add_eq_right,sign_mul]
  split <;> ring

end LeanPool.BinaryThreeWeight.Unrestricted.Four
