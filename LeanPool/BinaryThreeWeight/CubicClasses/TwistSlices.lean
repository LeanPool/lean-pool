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

public import LeanPool.BinaryThreeWeight.CubicClasses.TwistPlane
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Every parallel family on the quotient by a mark consists of quadratic
twists. Counting the three positive cosets gives the exact sum. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Twist
open Finset Bias Flats Slice

variable {g : V → ℤ} {a b l : Frequency} {u : V}

theorem lift_quad {q : V → ℤ} (h : IsQuad q) (e : Six →ₗ[ZMod 2] V) (x : V) :
    IsQuad (cut q e x) := by
  intro v
  obtain ⟨χ,s,add,eq⟩ := shift_quad h x (e v)
  refine ⟨fun i => χ (e i),fun i => s _,fun i j => by simp only [map_add,add],?_⟩
  intro i
  simpa only [diff,cut,map_zero,map_add] using eq (e i)

theorem cut_quad (h : ∀ v, IsQuad (diff g v)) (e : Six →ₗ[ZMod 2] V) (x : V)
    (u : Six) : IsQuad (diff (cut g e x) u) := by
  have eq : diff (cut g e x) u = cut (diff g (e u)) e x := by
    funext i; simp [diff,cut,add_assoc]
  rw [eq]
  exact lift_quad (h _) e x

theorem cut_pair (h : ∀ v, IsQuad (diff g v)) (e : Six →ₗ[ZMod 2] V) (x y : V) :
    IsQuad (fun i => cut g e x i * cut g e y i) := by
  have eq : (fun i => cut g e x i * cut g e y i) = cut (diff g (y-x)) e x := by
    funext i
    simp only [cut,diff,show x + e i + (y-x) = y + e i by
      rw [add_right_comm,add_sub_cancel]]
  rw [eq]
  exact lift_quad (h _) e x

open scoped Classical in
theorem cut_sum (s : IsSign g) (p : Plane g u a b) (lu : l u = 1)
    (e : Six ≃ₗ[ZMod 2] ↥(flat a b l)) {x : V} (nx : ¬(a x = 0 ∧ b x = 0)) :
    2 * (∑ i, cut g ((flat a b l).subtype.comp e.toLinearMap) x i) =
      sliceSum a b x g := by
  have t := Equiv.sum_comp e.toEquiv (fun v : ↥(flat a b l) => g (x+v.val))
  apply Eq.trans (congrArg (fun z : ℤ => 2*z) t)
  refine double_count (l:=l) p.2.1 p.2.2.1 lu ?_
  intro y hy
  have ne : diff g u y ≠ -1 := fun k => nx (by rw [← hy.1,← hy.2]; exact (p.2.2.2 y).mp k)
  rcases s y with m|m <;> rcases s (y+u) with n|n <;> rw [diff,m,n] at ne <;> omega

open scoped Classical in
theorem zero_sum (s : IsSign g) (p : Plane g u a b) : sliceSum a b 0 g = 0 := by
  let f (x : V) := if a x = 0 ∧ b x = 0 then g x else 0
  have anti (x : V) : f (x+u) = -f x := by
    simp only [f,map_add,p.2.1,p.2.2.1,add_zero]
    by_cases h : a x = 0 ∧ b x = 0
    · have d := (p.2.2.2 x).mpr h
      rw [ite_eq_left h,ite_eq_left h]
      rcases s x with m|m <;> rw [diff,m] at d <;> omega
    simp [h]
  have e : ∑ x, f (x+u) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight u) _
  simp only [anti,sum_neg_distrib] at e
  simp only [sliceSum,map_zero]
  change ∑ x, f x = 0
  omega

open scoped Classical in
theorem three_sum (s : IsSign g) (p : Plane g u a b) (lu : l u = 1)
    (total : ∑ x, g x = -184) (e : Six ≃ₗ[ZMod 2] ↥(flat a b l))
    {x y z : V} (hx : a x = 1 ∧ b x = 0) (hy : a y = 0 ∧ b y = 1)
    (hz : a z = 1 ∧ b z = 1) :
    let L := (flat a b l).subtype.comp e.toLinearMap
    (∑ i, cut g L x i) + (∑ i, cut g L y i) + (∑ i, cut g L z i) = -92 := by
  have a1 := cut_sum s p lu e (x:=x) (by simp [hx.1])
  have a2 := cut_sum s p lu e (x:=y) (by simp [hy.2])
  have a3 := cut_sum s p lu e (x:=z) (by simp [hz.2])
  have f : sliceSum a b 0 g + sliceSum a b x g + sliceSum a b y g + sliceSum a b z g =
      ∑ i, g i := by
    simp only [sliceSum,map_zero,hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have bin : ∀ t : ZMod 2, t=0 ∨ t=1 := by decide
    rcases bin (a i) with r|r <;> rcases bin (b i) with t|t <;> simp [r,t]
  rw [zero_sum s p] at f
  dsimp only
  omega

end LeanPool.BinaryThreeWeight.Unrestricted.Twist
