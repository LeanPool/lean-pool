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

public import LeanPool.BinaryThreeWeight.FrequencyCut
public import LeanPool.BinaryThreeWeight.Cubic64
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The marked plane with sum 256 gives three nonexceptional slices
of size 64 on a common subgroup. One has 14 positive signs, the other
two have 18. No change of coordinates is needed to choose a slice. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Finset Bias

namespace Slice
/-- The binary field used for slice coordinates. -/
abbrev Bit := ZMod 2

/-- The additive subgroup where all three frequencies vanish. -/
def subgroup (a b l : Frequency) : AddSubgroup V :=
  ((a.ker ⊓ b.ker) ⊓ l.ker : Submodule Bit V).toAddSubgroup

open scoped Classical in
theorem mem_group (a b l : Frequency) (v : V) :
    v ∈ subgroup a b l ↔ (a v = 0 ∧ b v = 0) ∧ l v = 0 := by
  simp [subgroup,LinearMap.mem_ker]

/-- The translate of `g` by `x` restricted to the common kernel. -/
def sub (a b l : Frequency) (x : V) (g : V → ℤ) (v : subgroup a b l) := g (x+v.val)

open scoped Classical in
theorem shift_sum (a b l : Frequency) (x : V) (g : V → ℤ) :
    (∑ v, sub a b l x g v) =
      ∑ y : V, if (a y = a x ∧ b y = b x) ∧ l y = l x then g y else 0 := by
  rw [← sum_filter]
  apply sum_bij (fun (v : subgroup a b l) _ => x+v.val)
  · intro v _
    obtain ⟨⟨ha,hb⟩,hl⟩ := (mem_group _ _ _ _).mp v.property
    simp [ha,hb,hl]
  · intro v _ w _ e
    exact Subtype.ext (add_left_cancel e)
  · intro y hy
    obtain ⟨_,⟨ha,hb⟩,hl⟩ := mem_filter.mp hy
    refine ⟨⟨y-x,(mem_group _ _ _ _).mpr ?_⟩,mem_univ _,?_⟩
    · simp [ha,hb,hl]
    change x+(y-x) = y
    exact add_sub_cancel _ _
  · intro v _
    rfl

open scoped Classical in
/-- The sum of `g` over all points sharing both frequency values with `x`. -/
def sliceSum (a b : Frequency) (x : V) (g : V → ℤ) :=
  ∑ y, if a y = a x ∧ b y = b x then g y else 0

open scoped Classical in
theorem double_count {a b l : Frequency} {u x : V} {g : V → ℤ}
    (au : a u = 0) (bu : b u = 0) (lu : l u = 1)
    (per : ∀ y, a y = a x ∧ b y = b x → g (y + u) = g y) :
    2 * (∑ v, sub a b l x g v) = sliceSum a b x g := by
  let k (y : V) := if (a y = a x ∧ b y = b x) ∧ l y = l x then g y else 0
  have point (y : V) : k y + k (y+u) = if a y = a x ∧ b y = b x then g y else 0 := by
    simp only [k,map_add,au,bu,lu,add_zero]
    by_cases h : a y = a x ∧ b y = b x
    · simp only [h,true_and,ite_true,per y h]
      have e : l y + 1 = l x ↔ l y ≠ l x :=
        (by decide : ∀ i j : Bit, i+1 = j ↔ i ≠ j) _ _
      by_cases t : l y = l x <;> simp [e,t]
    simp only [h,false_and,ite_false,zero_add]
  have perm : ∑ y, k (y+u) = ∑ y, k y := Equiv.sum_comp (Equiv.addRight u) k
  rw [shift_sum]
  change 2 * (∑ y, k y) = _
  rw [two_mul]
  nth_rw 2 [← perm]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => point y

open scoped Classical in
theorem char_sum (a b : Frequency) (x : V) (g : V → ℤ) :
    4 * sliceSum a b x g = (∑ y, g y) + bitSign (a x) * transform g a +
        bitSign (b x) * transform g b + bitSign ((a+b) x) * transform g (a+b) := by
  simp only [sliceSum,transform,mul_sum,← sum_add_distrib,LinearMap.add_apply]
  apply sum_congr rfl
  intro y _
  have c : ∀ i j k r : Bit, 4 * (if i = k ∧ j = r then (1:ℤ) else 0) =
      1 + bitSign k * bitSign i + bitSign r * bitSign j + bitSign (k+r) * bitSign (i+j) :=
    by decide +kernel
  have h := c (a y) (b y) (a x) (b x)
  calc
    _ = g y * (4 * (if a y = a x ∧ b y = b x then (1:ℤ) else 0)) := by split <;> ring
    _ = _ := by rw [h]; ring

open scoped Classical in
/-- Jointly surjective forms with a third independent form have a common kernel of size 64. -/
theorem size_of_joint_surjective {a b l : Frequency} {u : V}
    (surjective : ∀ c d : Bit, ∃ x, a x = c ∧ b x = d)
    (au : a u = 0) (bu : b u = 0) (lu : l u = 1) : Fintype.card (subgroup a b l) = 64 := by
  let f : V → ℤ := fun _ => 1
  have vanish (w : Frequency) (y : V) (e : w y = 1) : transform f w = 0 := by
    simp only [transform,f,one_mul]
    have z : ¬∀ x, w.toAddMonoidHom x = 0 := by
      intro k
      exact one_ne_zero (e.symm.trans (k y))
    exact (orthogonal w.toAddMonoidHom).trans (ite_eq_right z)
  obtain ⟨x,hx,hx'⟩ := surjective 1 0
  obtain ⟨y,_,hy⟩ := surjective 0 1
  have t := char_sum a b 0 f
  have d := double_count (x:=0) (g:=f) au bu lu (fun _ _ => rfl)
  rw [vanish a x hx,vanish b y hy,vanish (a+b) x (by rw [LinearMap.add_apply,hx,hx',add_zero]),
    ← d] at t
  norm_num [sub,f,card] at t
  omega

open scoped Classical in
theorem size {g : V → ℤ} {a b l : Frequency} {u : V}
    (p : PlaneData g u a b) (lu : l u = 1) : Fintype.card (subgroup a b l) = 64 :=
  size_of_joint_surjective p.1 p.2.1 p.2.2.1 lu

theorem restricted {g : V → ℤ} (s : Spectrum g) (a b l : Frequency) (x : V)
    (v : subgroup a b l) : IsQuad (diff (sub a b l x g) v) := by
  have e : diff (sub a b l x g) v = fun w : subgroup a b l => diff g v.val (x+w.val) := by
    funext w
    simp [diff,sub,add_assoc]
  rw [e]
  intro y
  obtain ⟨χ,hχ,add,eq⟩ := s.cubic v.val y.val
  refine ⟨fun z => χ z.val,fun _ => hχ _,fun _ _ => add _ _,?_⟩
  intro w
  have hx := eq x
  have h := eq (x+w.val)
  rw [add,← mul_assoc,← hx] at h
  simpa only [diff,AddSubgroup.coe_add,AddSubgroup.coe_zero,add_zero,← add_assoc] using h

open scoped Classical in
theorem total {g : V → ℤ} {a b l : Frequency} {u x : V} (s : Spectrum g)
    (p : PlaneData g u a b) (lu : l u = 1) (nz : ¬(a x = 0 ∧ b x = 0)) :
    8 * (∑ v, sub a b l x g v) = -184 + bitSign (a x) * transform g a +
      bitSign (b x) * transform g b + bitSign (a x + b x) * transform g (a+b) := by
  have per (y : V) (h : a y = a x ∧ b y = b x) : g (y+u) = g y := by
    have ne : diff g u y ≠ -1 := fun e => nz (by
      rw [← h.1,← h.2]; exact (p.2.2.2.1 y).mp e)
    rcases s.pm y with t|t <;> rcases s.pm (y+u) with r|r <;>
      rw [diff,t,r] at ne <;> omega
  have t := char_sum a b x g
  rw [← double_count p.2.1 p.2.2.1 lu per,s.total,LinearMap.add_apply,← mul_assoc] at t
  exact t

end Slice
end LeanPool.BinaryThreeWeight.Unrestricted
