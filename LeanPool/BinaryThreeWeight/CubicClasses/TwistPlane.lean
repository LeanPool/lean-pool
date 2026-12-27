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

public import LeanPool.BinaryThreeWeight.CubicClasses.TwistTriple
public import LeanPool.BinaryThreeWeight.SliceRank
public import LeanPool.BinaryThreeWeight.Slices
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Translate to the exceptional coset of a marked derivative.
This does not require a spectrum bound or a sign normalization at zero. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Twist
open Finset Bias Flats Slice

/-- Two independent forms that vanish on the direction and cut out the negative set of its
multiplicative difference. -/
def Plane (g : V → ℤ) (u : V) (a b : Frequency) : Prop :=
  (∀ c d : ZMod 2, ∃ x, a x = c ∧ b x = d) ∧
  a u = 0 ∧ b u = 0 ∧
  (∀ x, diff g u x = -1 ↔ a x = 0 ∧ b x = 0)

open scoped Classical in
theorem shift_plane {g : V → ℤ} (pm : IsSign g) {u : V} (m : Marked g u 128) :
    ∃ (w : V) (a b : Frequency), Plane (fun x => g (w+x)) u a b := by
  let R := rad (diff g u)
  let N := univ.filter fun v => ¬diff g u v = 1
  have mem (v : V) : v ∈ N ↔ diff g u v = -1 := by
    simp only [N,mem_filter,mem_univ,true_and]
    rcases pm.diff_sign u v with h|h <;> omega
  have total : ∑ x, diff g u x = 256 := m.2.1
  have size : N.card = 128 := by
    have k := (pm.diff_sign u).total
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
  obtain ⟨p,sur,ker⟩ := quotient_pair R m.2.2
  let a : Frequency := (LinearMap.proj 0).comp p
  let b : Frequency := (LinearMap.proj 1).comp p
  have du : u+u=0 := by
    funext i
    exact (by decide : ∀ z : ZMod 2, z+z=0) _
  have hu : u ∈ R := by
    refine ⟨1,fun x => ?_⟩
    rw [diff,diff,add_assoc,du,add_zero,mul_comm,mul_one]
  have pu := (ker u).mpr hu
  refine ⟨w,a,b,?_,congrFun pu 0,congrFun pu 1,?_⟩
  · intro i j
    obtain ⟨x,h⟩ := sur ![i,j]
    exact ⟨x,congrFun h 0,congrFun h 1⟩
  intro x
  have e : diff (fun z => g (w+z)) u x = diff g u (w+x) := by simp [diff,add_assoc]
  rw [e,← mem,← eq]
  constructor
  · intro h
    obtain ⟨v,_,ev⟩ := mem_image.mp h
    have t : p x = 0 := (ker x).mpr (add_left_cancel (show w+v.val=w+x from ev) ▸ v.property)
    exact ⟨congrFun t 0,congrFun t 1⟩
  rintro ⟨ha,hb⟩
  have t : p x = 0 := by
    funext j
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) j with rfl|rfl
    · exact ha
    exact hb
  exact mem_image.mpr ⟨⟨x,(ker x).mp t⟩,mem_univ _,rfl⟩

open scoped Classical in
theorem six_size {g : V → ℤ} {a b l : Frequency} {u : V}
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

open scoped Classical in
/-- Common kernel of the three forms, viewed as a binary submodule. -/
def flat (a b l : Frequency) := a.ker ⊓ b.ker ⊓ l.ker

open scoped Classical in
theorem coordinates {g : V → ℤ} {a b l : Frequency} {u : V}
    (p : Plane g u a b) (lu : l u = 1) :
    Nonempty (Six ≃ₗ[ZMod 2] ↥(flat a b l)) := by
  have d : Fintype.card ↥(flat a b l) = 64 := six_size p lu
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at d
  have eq : Module.finrank (ZMod 2) ↥(flat a b l) = 6 :=
    (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective d
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [eq,Module.finrank_fin_fun])⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Twist
