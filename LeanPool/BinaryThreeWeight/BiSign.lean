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

public import LeanPool.BinaryThreeWeight.SecondSlice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Derive the rectangle and parity conditions of an 8 by 8 slice
from a quadratic twist of two punctured three-flats. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias

variable {G X Y : Type} [AddCommGroup G] [AddCommGroup X] [AddCommGroup Y]

theorem compose_quad {q : G → ℤ} (h : IsQuad q) (p : X →+ G) (t : G) :
    IsQuad (fun x => q (t+p x)) := by
  intro u
  obtain ⟨a,pm,mul,eq⟩ := h (p u)
  refine ⟨fun x => a (p x),fun _ => pm _,fun x y => by simp only [map_add,mul],?_⟩
  intro x
  have e := eq (t + p x)
  rw [mul,← mul_assoc,← eq t] at e
  simpa only [diff,map_add,map_zero,add_zero,zero_add,add_assoc] using e

/-- The second multiplicative difference of `q` at the origin. -/
def polar (q : G → ℤ) (x y : G) := diff (diff q x) y 0

theorem polar_comm (q : G → ℤ) (x y : G) : polar q x y = polar q y x := by
  simp only [polar,diff,add_comm x y,zero_add]
  ring

theorem polar_sign {q : G → ℤ} (pm : IsSign q) (x : G) : IsSign (polar q x) :=
  fun y => (pm.diff_sign x).diff_sign y 0

theorem polar_values {q : G → ℤ} (h : IsQuad q) (pm : IsSign q) (u : G) :
    (∀ x y, diff (diff q u) y x = polar q u y) ∧
    (∀ y z, polar q u (y+z) = polar q u y * polar q u z) := by
  obtain ⟨a,s,add,eq⟩ := h u
  have c (x y : G) : diff (diff q u) y x = a y := by
    rw [diff,eq (x+y),eq x,add]
    rcases pm.diff_sign u 0 with p|p <;> rcases s x with t|t <;> rw [p,t] <;> ring
  simp only [polar,c,add,implies_true,and_self]

open scoped Classical in
/-- Multiply the sign table by the negative product of the two pole signs. -/
noncomputable def twist (q : X × Y → ℤ) (x : X) (y : Y) := -pole x * pole y * q (x,y)

theorem pole_sign (x : X) : pole x = 1 ∨ pole x = -1 := by
  unfold pole
  split <;> simp

theorem psq (x : X) : pole x ^ 2 = 1 := by rcases pole_sign x with e|e <;> rw [e] <;> decide

theorem rectangles {q : X × Y → ℤ} (h : IsQuad q) (pm : IsSign q) :
    ∃ B : X → Y → ℤ, Bi B ∧ ∀ x y u v, twist q (x+u) (y+v) * twist q (x+u) y *
      twist q x (y+v) * twist q x y = B u v := by
  let B (u : X) (v : Y) := polar q (u,0) (0,v)
  refine ⟨B,⟨fun _ _ => polar_sign pm _ _,?_,?_⟩,?_⟩
  · intro x u y
    unfold B
    rw [polar_comm q (x+u,0),polar_comm q (x,0),polar_comm q (u,0)]
    simpa only [Prod.mk_add_mk,zero_add] using (polar_values h pm (0,y)).2 (x,0) (u,0)
  · intro x y v
    simpa only [B,Prod.mk_add_mk,zero_add] using (polar_values h pm (x,0)).2 (0,y) (0,v)
  intro x y u v
  unfold B
  rw [← (polar_values h pm (u,0)).1 (x,y) (0,v)]
  simp only [twist,diff,Prod.mk_add_mk,add_zero]
  calc
    _ = pole x ^ 2 * pole y ^ 2 * pole (x+u) ^ 2 * pole (y+v) ^ 2 *
        (q (x,y) * q (x+u,y) * (q (x,y+v) * q (x+u,y+v))) := by ring
    _ = _ := by rw [psq,psq,psq,psq]; ring

variable [Fintype X] [Fintype Y]

open scoped Classical in
theorem from_quad {q : X × Y → ℤ} (h : IsQuad q) (pm : IsSign q)
    (n : Fintype.card X = 8) (m : Fintype.card Y = 8)
    (total : (∑ x, ∑ y, twist q x y) = -28) : Tableau (twist q) := by
  have signs (x : X) : IsSign (twist q x) := by
    intro y
    rcases pole_sign x with a|a <;> rcases pole_sign y with b|b <;>
      rcases pm (x,y) with c|c <;> simp [twist,a,b,c]
  refine ⟨n,m,signs,total,?_,rectangles h pm⟩
  intro x
  let p : Y →+ X × Y :=
    { toFun := fun y => (0,y), map_zero' := rfl, map_add' := fun _ _ => by simp }
  have k : IsQuad (fun y => q (x,y)) := by
    simpa [p] using compose_quad h p (x,0)
  have dk := k.square_dvd
  rw [m] at dk
  have dv : 4 ∣ ∑ y, q (x,y) := by
    have mid : 32 ∣ (2 * ∑ y, q (x,y))^2 := by rw [mul_pow]; exact mul_dvd_mul (dvd_refl 4) dk
    have := root8 mid
    omega
  have formula : (∑ y, twist q x y) = pole x * ((∑ y, q (x,y)) - 2*q (x,0)) := by
    have e (y : Y) : twist q x y = pole x * (q (x,y) - if y = 0 then 2*q (x,0) else 0) := by
      by_cases hy : y = 0 <;> by_cases hx : x = 0 <;> simp [hy,hx,twist,pole] <;> ring
    simp only [e,← mul_sum,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  have le := sum_le_sum (s:=univ) fun y _ =>
    (show twist q x y ≤ 1 by rcases signs x y with w|w <;> omega)
  have ge := sum_le_sum (s:=univ) fun y _ =>
    (show -1 ≤ twist q x y by rcases signs x y with w|w <;> omega)
  norm_num [m] at le ge
  dsimp only
  rcases pole_sign x with a|a <;> rcases pm (x,0) with b|b <;>
    rw [a,b] at formula <;> omega

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
