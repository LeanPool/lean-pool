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

public import LeanPool.BinaryThreeWeight.DoubleRank
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The plane calculation for arbitrary multiplicities. Adapted from the
spectrum calculations in RankTwo, PlaneBound and Slices at dd2610d. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Repeat
open Finset Bias Flats

open scoped Classical in
/-- Two frequencies defining the negative locus of the difference and transform values of 72. -/
def Plane (g : V → ℤ) (u : V) (a b : Frequency) : Prop :=
  (∀ c d : ZMod 2, ∃ x, a x = c ∧ b x = d) ∧
  a u = 0 ∧ b u = 0 ∧
  (∀ x, diff g u x = -1 ↔ a x = 0 ∧ b x = 0) ∧
  ((∑ x, g x) = -216 ∧ transform g a = 72 ∧ transform g b = 72 ∧
   transform g (a+b) = 72)

namespace Data
variable {g : V → ℤ} (s : Data g)
include s

open scoped Classical in
theorem no_opposite (a b : Frequency) : transform g a + transform g b ≠ 0 := by
  obtain ⟨i,_,e⟩ := s.frequencies a
  obtain ⟨j,_,f⟩ := s.frequencies b
  omega

open scoped Classical in
theorem changes_span (u : V) (ne : u ≠ 0) (l : Frequency) :
    ∃ x, diff g u x = -1 ∧ l x = 0 := by
  by_contra! h
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! z
    exact ne (funext z)
  let a : Frequency := LinearMap.proj j
  have hu : a u = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ hj
  have shift (x : V) : bitSign (a (x+u)) = -bitSign (a x) := by
    rw [map_add,hu]
    exact (by decide : ∀ b : ZMod 2, bitSign (b+1) = -bitSign b) _
  have neg (x : V) : diff g u x = -1 → l x = 1 := fun z =>
    (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (h x z)
  have lu : l u = 0 := by
    obtain ⟨x,hx⟩ := Classical.not_forall.mp (s.aperiodic u ne)
    have a0 : diff g u x = -1 := by
      rcases s.pm x with f|f <;> rcases s.pm (x+u) with t|t <;>
        rw [diff,f,t] <;> omega
    have a1 : diff g u (x+u) = -1 := by
      rw [diff,add_assoc,dbl,add_zero,mul_comm]
      exact a0
    have e := neg _ a1
    rw [map_add,neg _ a0] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  let F (x : V) := g x * bitSign (a x) + g x * bitSign ((a+l) x)
  have anti (x : V) : F (x+u) = - F x := by
    have mul (v w : ZMod 2) : bitSign (v+w) = bitSign v * bitSign w := sign_add _ _
    simp only [F,LinearMap.add_apply,mul,shift,show l (x+u) = l x by rw [map_add,lu,add_zero]]
    by_cases t : g (x+u) = g x
    · rw [t]; ring
    have f : diff g u x = -1 := by
      rcases s.pm x with f|f <;> rcases s.pm (x+u) with r|r <;>
        rw [diff,f,r] <;> omega
    rw [neg _ f,show bitSign 1 = -1 by rfl]
    ring
  have t : ∑ x, F (x+u) = ∑ x, F x := Equiv.sum_comp (Equiv.addRight u) F
  simp only [anti,sum_neg_distrib] at t
  apply s.no_opposite a (a+l)
  rw [transform,transform,← sum_add_distrib]
  change ∑ x, F x = 0
  omega

open scoped Classical in
theorem rank_two_radical {u : V} (m : Marked g u 128) (x : V) :
    diff g u x = -1 ↔ x ∈ rad (diff g u) := by
  let R := rad (diff g u)
  let N := univ.filter fun v => ¬diff g u v = 1
  have mem (v : V) : v ∈ N ↔ diff g u v = -1 := by
    simp only [N,mem_filter,mem_univ,true_and]
    rcases s.pm.diff_sign u v with h|h <;> omega
  have total : ∑ x, diff g u x = 256 := m.2.1
  have size : N.card = 128 := by
    have k := (s.pm.diff_sign u).total
    rw [total,card,plus] at k
    have e := card_filter_add_card_filter_not (s := univ) fun v => diff g u v = 1
    rw [card_univ,card] at e
    unfold N
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < N.card by omega)
  let f (r : R) := w + r.val
  have incl : univ.image f ⊆ N := by
    intro y hy
    obtain ⟨r,_,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha⟩ := r.property
    have t : ∑ v, diff g u (v+r.val) = ∑ v, diff g u v :=
      Equiv.sum_comp (Equiv.addRight r.val) _
    simp_rw [ha] at t
    rw [← sum_mul,total] at t
    apply (mem _).mpr
    rw [show f r = w+r.val from rfl,ha,show a = 1 by omega,mul_one]
    exact (mem _).mp hw
  have eq : univ.image f = N := by
    apply eq_of_subset_of_card_le incl
    rw [size,card_image_of_injective _ (show Function.Injective f from
      fun _ _ h => Subtype.ext (add_left_cancel h)),card_univ,show Fintype.card R = 128 from m.2.2]
  obtain ⟨p,_,ker⟩ := quotient_pair R m.2.2
  have z : p w = 0 := by
    funext i
    obtain ⟨v,hv,t⟩ := s.changes_span u m.1 ((LinearMap.proj i).comp p)
    obtain ⟨r,_,e⟩ := mem_image.mp (eq.symm ▸ (mem v).mpr hv : v ∈ univ.image f)
    change p v i = 0 at t
    rw [← e,show f r = w+r.val from rfl,map_add,(ker r.val).mpr r.property,add_zero] at t
    exact t
  have wh : w ∈ R := (ker w).mp z
  rw [← mem,← eq]
  constructor
  · intro h
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    exact R.add_mem wh r.property
  intro h
  exact mem_image.mpr ⟨⟨w+x,R.add_mem wh h⟩,mem_univ _,
    by change w + (w+x) = x; rw [← add_assoc,dbl,zero_add]⟩

theorem rank_two_negative {u : V} (m : Marked g u 128) : g u = -1 := by
  have t := (s.rank_two_radical m 0).mpr (AddSubgroup.zero_mem _)
  rwa [diff,s.zero,one_mul,zero_add] at t

open scoped Classical in
theorem plane_sum {u : V} {a b : Frequency} (au : a u = 0) (bu : b u = 0)
    (neg : ∀ x, diff g u x = -1 ↔ a x = 0 ∧ b x = 0) :
    transform g a + transform g b + transform g (a+b) = -(∑ x, g x) := by
  let H (x : V) := g x + g x * bitSign (a x) + g x * bitSign (b x) +
    g x * bitSign ((a+b) x)
  have anti (x : V) : H (x+u) = -H x := by
    simp only [H,LinearMap.add_apply,map_add,au,bu,add_zero]
    by_cases e : a x = 0 ∧ b x = 0
    · have r := (neg x).mpr e
      rw [diff] at r
      have f : g (x+u) = -g x := by
        rcases s.pm x with k|k <;> rw [k] at r ⊢ <;> omega
      rw [f]; ring
    have vanish : 1 + bitSign (a x) + bitSign (b x) + bitSign (a x + b x) = 0 :=
      (by decide : ∀ c d : ZMod 2, ¬(c = 0 ∧ d = 0) →
        1 + bitSign c + bitSign d + bitSign (c+d) = 0) _ _ e
    have k (n : ℤ) : n + n * bitSign (a x) + n * bitSign (b x) +
        n * bitSign (a x + b x) = 0 := by
      simpa only [mul_add,mul_one,mul_zero] using congrArg (n * ·) vanish
    rw [k,k,neg_zero]
  have eq : ∑ x, H (x+u) = ∑ x, H x := Equiv.sum_comp (Equiv.addRight u) H
  simp only [anti,sum_neg_distrib] at eq
  have z : ∑ x, H x = 0 := by omega
  simp only [H,sum_add_distrib] at z
  unfold transform
  omega

theorem rank_two_plane {u : V} (m : Marked g u 128) :
    ∃ a b, Plane g u a b := by
  obtain ⟨p,sur,ker⟩ := quotient_pair _ m.2.2
  let a : Frequency := (LinearMap.proj 0).comp p
  let b : Frequency := (LinearMap.proj 1).comp p
  have neg (x : V) : diff g u x = -1 ↔ a x = 0 ∧ b x = 0 := by
    rw [s.rank_two_radical m,← ker]
    constructor
    · intro e
      exact ⟨congrFun e 0,congrFun e 1⟩
    intro h
    funext j
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) j with rfl|rfl
    · exact h.1
    exact h.2
  have v : u+u = 0 := by
    funext i
    exact (by decide : ∀ t : ZMod 2, t+t=0) _
  obtain ⟨au,bu⟩ := (neg u).mp (by rw [diff,v,s.zero,mul_one,s.rank_two_negative m])
  refine ⟨a,b,?_,au,bu,neg,?_⟩
  · intro c d
    obtain ⟨x,e⟩ := sur ![c,d]
    exact ⟨x,congrFun e 0,congrFun e 1⟩
  have low := s.total
  have z := s.plane_sum au bu neg
  obtain ⟨i,hi,fi⟩ := s.frequencies a
  obtain ⟨j,hj,fj⟩ := s.frequencies b
  obtain ⟨k,hk,fk⟩ := s.frequencies (a+b)
  omega

end Data

namespace Plane
open Slice
open scoped Classical in
theorem size {g : V → ℤ} {a b l : Frequency} {u : V}
    (p : Plane g u a b) (lu : l u = 1) : Fintype.card (subgroup a b l) = 64 := by
  let f : V → ℤ := fun _ => 1
  have vanish (w : Frequency) (y : V) (e : w y = 1) : transform f w = 0 := by
    simp only [transform,f,one_mul]
    have z : ¬∀ x, w.toAddMonoidHom x = 0 := by
      intro k
      exact one_ne_zero (e.symm.trans (k y))
    exact (orthogonal w.toAddMonoidHom).trans (ite_eq_right z)
  obtain ⟨x,hx,hx'⟩ := p.1 1 0
  obtain ⟨y,_,hy⟩ := p.1 0 1
  have t := char_sum a b 0 f
  have d := double_count (x:=0) (g:=f) p.2.1 p.2.2.1 lu (fun _ _ => rfl)
  rw [vanish a x hx,vanish b y hy,vanish (a+b) x (by rw [LinearMap.add_apply,hx,hx',add_zero]),
    ← d] at t
  norm_num [sub,f,card] at t
  omega

variable {g : V → ℤ} {u : V} {a b : Frequency} (t : Plane g u a b)
include t

theorem sum_off (x : V) (h : ¬(a x = 0 ∧ b x = 0)) :
    sliceSum a b x g = -72 := by
  have m := Slice.char_sum a b x g
  obtain ⟨tot,A,B,C⟩ := t.2.2.2.2
  rw [tot,A,B,C,LinearMap.add_apply] at m
  have k := (by decide : ∀ i j : ZMod 2, ¬(i = 0 ∧ j = 0) →
    -216 + bitSign i * 72 + bitSign j * 72 + bitSign (i+j) * 72 = -288) _ _ h
  omega

open scoped Classical in
theorem shift_off (s : Data g) {x : V} (h : ¬(a x = 0 ∧ b x = 0)) :
    g (x+u) = g x := by
  have ne : diff g u x ≠ -1 := fun e => h ((t.2.2.2.1 x).mp e)
  rcases s.pm x with r|r <;> rcases s.pm (x+u) with w|w <;>
    rw [diff,r,w] at ne <;> omega

open scoped Classical in
theorem small (s : Data g) {x : V} (h : ¬(a x = 0 ∧ b x = 0))
    {l : Frequency} (lu : l u = 1) : SmallCubic (sub a b l x g) := by
  refine ⟨size t lu, dblH, fun z => s.pm _, ?_, ?_⟩
  · intro v
    have e : diff (sub a b l x g) v = fun w : subgroup a b l => diff g v.val (x+w.val) := by
      funext w
      simp [diff,sub,add_assoc]
    rw [e]
    exact (shift_quad (s.cubic v.val) x).restrict _
  have per (y : V) (k : a y = a x ∧ b y = b x) : g (y+u) = g y :=
    t.shift_off s (by rwa [k.1,k.2])
  have k := double_count t.2.1 t.2.2.1 lu per
  rw [t.sum_off x h] at k
  omega

end Plane
end LeanPool.BinaryThreeWeight.Unrestricted.Repeat
