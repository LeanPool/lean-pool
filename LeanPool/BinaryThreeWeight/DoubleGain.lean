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

public import LeanPool.BinaryThreeWeight.DoublePlane
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A quadratic sign has equal positive mass on all positively biased
cosets of a subgroup. This will transfer one large slice direction. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Repeat
open Finset Bias Flats Slice

variable {H : AddSubgroup V} {g : V → ℤ}

open scoped Classical in
theorem coset_lower (s : IsSign g) (size : Fintype.card H = 128) (p : H) (z : V) :
    -128 - 2 * mass H g z ≤ mass H (diff g p.val) z ∧
    -128 + 2 * mass H g z ≤ mass H (diff g p.val) z := by
  let f := onCoset H g z
  have sign : IsSign f := fun x => s _
  have point (x : H) : -1 - f x - f (x+p) ≤ diff f p x ∧
      -1 + f x + f (x+p) ≤ diff f p x := by
    rcases sign x with a|a <;> rcases sign (x+p) with b|b <;> rw [diff,a,b] <;> decide
  have le := sum_le_sum (s := univ) fun x _ => (point x).1
  have ge := sum_le_sum (s := univ) fun x _ => (point x).2
  have sh : ∑ x, f (x+p) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight p) _
  rw [sum_sub_distrib,sum_sub_distrib,sh,sum_const,card_univ,size,nsmul_eq_mul] at le
  rw [sum_add_distrib,sum_add_distrib,sh,sum_const,card_univ,size,nsmul_eq_mul] at ge
  rw [← ac_onCoset]
  change -128 - 2 * ∑ x, f x ≤ ∑ x, diff f p x ∧
    -128 + 2 * ∑ x, f x ≤ ∑ x, diff f p x
  omega

open scoped Classical in
theorem equal_positive_mass (s : IsSign g) (q : IsQuad g) (size : Fintype.card H = 128)
    {x z : V} (hx : 0 < mass H g x) (hz : 0 < mass H g z) : mass H g x = mass H g z := by
  have eq (p : H) : ac (onCoset H g x) p = ac (onCoset H g z) p := by
    obtain ⟨χ,t,add,e⟩ := q p.val
    let w := ∑ h : H, χ h.val
    have val (y : V) (hy : 0 < mass H g y) : mass H (diff g p.val) y = w := by
      have a : mass H (diff g p.val) y = diff g p.val y * w := by
        unfold mass onCoset w
        rw [mul_sum]
        apply sum_congr rfl
        intro h _
        rw [e (y+h.val), e y,add,mul_assoc]
      have b := (coset_lower s size p y).2
      have k : w = 128 ∨ w = 0 := by
        have v := Bias.char_sum (fun h : H => χ h.val) (fun h => t _) (fun h j => add _ _)
        rw [size] at v
        exact v
      rw [a] at b ⊢
      rcases s.diff_sign p.val y with v|v <;> rw [v] at b ⊢ <;> omega
    rw [ac_onCoset,ac_onCoset,val x hx,val z hz]
  have a := sum_congr (s₁ := univ) rfl fun p _ => eq p
  rw [ac_sum,ac_sum] at a
  change (mass H g x)^2 = (mass H g z)^2 at a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with h|h <;> omega

open scoped Classical in
theorem sum_on_radical (s : Data g) {u : V} {a b : Frequency}
    (m : Marked g u 128) (t : Plane g u a b) (f : V → ℤ) (x : V) :
    mass (rad (diff g u)) f x = sliceSum a b x f := by
  let R := rad (diff g u)
  have mem (y : V) : y ∈ R ↔ a y = 0 ∧ b y = 0 :=
    (s.rank_two_radical m y).symm.trans (t.2.2.2.1 y)
  rw [sliceSum,← sum_filter]
  apply sum_bij (fun (v : R) _ => x+v.val)
  · intro v _
    obtain ⟨ha,hb⟩ := (mem _).mp v.property
    simp [ha,hb]
  · intro v _ w _ e
    exact Subtype.ext (add_left_cancel e)
  · intro y hy
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hy
    refine ⟨⟨y-x,(mem _).mpr ?_⟩,mem_univ _,?_⟩
    · simp [ha,hb]
    exact add_sub_cancel _ _
  · intro v _
    rfl

open scoped Classical in
theorem gain (s : Data g) {u x : V} {a b l : Frequency} (m : Marked g u 128)
    (t : Plane g u a b) (nx : ¬(a x = 0 ∧ b x = 0)) (lu : l u = 1)
    (v : subgroup a b l) (big : ac (sub a b l x g) v = 32) :
    ac g v.val + ac g (v.val+u) = 384 := by
  let R := rad (diff g u)
  have sz : Fintype.card R = 128 := m.2.2
  have mem : v.val ∈ R := (s.rank_two_radical m _).mp
    ((t.2.2.2.1 _).mpr ((mem_group _ _ _ _).mp v.property).1)
  let f := diff g v.val
  have per (y : V) (a0 : a y = a x ∧ b y = b x) : f (y+u) = f y := by
    have nv := ((mem_group _ _ _ _).mp v.property).1
    have nx' : ¬(a (y+v.val) = 0 ∧ b (y+v.val) = 0) := by
      rwa [map_add,map_add,nv.1,nv.2,add_zero,add_zero,a0.1,a0.2]
    unfold f
    rw [diff,diff,t.shift_off s (by rwa [a0.1,a0.2]),add_right_comm,t.shift_off s nx']
  have mx : mass R f x = 64 := by
    rw [sum_on_radical s m t,← double_count t.2.1 t.2.2.1 lu per]
    have eq : ∑ w, sub a b l x f w = ac (sub a b l x g) v := by
      simp only [f,ac,diff,sub,AddSubgroup.coe_add,add_assoc]
    rw [eq,big]
    decide
  have mz (z : V) (nz : diff g u z ≠ -1) : mass R f z = 64 := by
    have e : mass R g z = -72 := by
      rw [sum_on_radical s m t]
      exact t.sum_off z (fun h => nz ((t.2.2.2.1 z).mpr h))
    have lb : -128 - 2 * mass R g z ≤ mass R f z :=
      (coset_lower s.pm sz ⟨v.val,mem⟩ z).1
    rw [← mx]
    exact equal_positive_mass (g := f) (s.pm.diff_sign _) (s.cubic _) sz (by omega) (by omega)
  have inv (p : R) (z : V) : diff g u (z+p.val) = diff g u z := by
    obtain ⟨r,hr⟩ := p.property
    have sh : ∑ w, diff g u (w+p.val) = ∑ w, diff g u w :=
      Equiv.sum_comp (Equiv.addRight p.val) _
    simp_rw [hr] at sh
    have k : ac g u = 256 := m.2.1
    rw [← sum_mul,← ac,k] at sh
    rw [hr,show r = 1 by omega,mul_one]
  let F (z : V) := f z + diff g (v.val+u) z
  have point (z : V) : F z = f z * (1 + diff g u z) := by
    have b : diff g u (z+v.val) = diff g u z := inv ⟨v.val,mem⟩ z
    unfold F f
    rw [mul_add,mul_one,← b]
    simp only [diff,← add_assoc]
    rcases s.pm (z+v.val) with r|r <;> rw [r] <;> ring
  have row (z : V) : mass R F z = 64 * (1 + diff g u z) := by
    unfold mass onCoset
    simp only [point,inv,← sum_mul]
    change mass R f z * _ = _
    rcases s.pm.diff_sign u z with h|h
    · rw [mz z (by omega)]
    rw [h]
    ring
  have tot : ∑ z, mass R F z = 128 * ∑ z, F z := by
    have sh (p : R) : ∑ z, onCoset R F z p = ∑ z, F z :=
      Equiv.sum_comp (Equiv.addRight p.val) _
    unfold mass
    rw [sum_comm]
    simp only [sh,sum_const,card_univ,sz,nsmul_eq_mul]
    norm_num
  simp only [row] at tot
  have k : ac g u = 256 := m.2.1
  unfold F f at tot
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,card,nsmul_eq_mul,← ac,k,
    sum_add_distrib,← ac,← ac] at tot
  omega

end LeanPool.BinaryThreeWeight.Unrestricted.Repeat
