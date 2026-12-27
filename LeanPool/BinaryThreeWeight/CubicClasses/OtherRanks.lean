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

public import LeanPool.BinaryThreeWeight.CubicClasses.RankTwoFrame

/-! The two extreme ranks and the rank-one factors, without enumeration. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

open scoped Classical in
theorem rank_zero {A : Mat} (h : Fintype.card (LinearMap.ker A) = 8) : A=0 := by
  have b := (Fintype.bijective_iff_injective_and_card (LinearMap.ker A).subtype).mpr
    ⟨Submodule.subtype_injective _,h.trans tri_size.symm⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := b.2 x
  exact y.property

open scoped Classical in
theorem one_factor {A : Mat} {l : Dual} (h : Fintype.card (LinearMap.ker A) = 4)
    (p : LinearMap.ker A ≤ LinearMap.ker l) (hl : l ≠ 0)
    {u : Tri} (hu : l u = 1) :
    A u≠0 ∧ ∀ x y, A x y=l x*A u y := by
  have e := (Fintype.bijective_iff_injective_and_card (Submodule.inclusion p)).mpr
    ⟨Submodule.inclusion_injective _,h.trans (form_ker hl).symm⟩
  have k (x : Tri) (hx : l x=0) : A x=0 := by
    obtain ⟨a,b⟩ := e.2 (⟨x,hx⟩ : LinearMap.ker l)
    have w : a.val=x := congrArg Subtype.val b
    rw [← w]; exact a.property
  constructor
  · intro bad
    exact one_ne_zero (hu.symm.trans (show l u=0 from p bad))
  intro x y
  rcases bits (l x) with t|t
  · rw [k x t,t,zero_mul]; rfl
  have z := k (x+u) (by rw [map_add,t,hu,twice])
  rw [map_add] at z
  rw [t,one_mul,(binary_zero _ _).mp z]

open scoped Classical in
theorem rank_one_right {A : Mat} {m : Dual} {v : Tri}
    (h : Fintype.card (LinearMap.ker A) = 4) (hm : m ≠ 0) (hv : A v = m) :
    ∃ l : Dual, l≠0 ∧ ∀ x y, A x y=l x*m y := by
  obtain ⟨w,hw⟩ := unit_at hm
  let l := A.flip w
  have lv : l v=1 := by change A v w=1; rw [hv,hw]
  have hl : l≠0 := fun e => one_ne_zero (lv.symm.trans (congrArg (fun p : Dual => p v) e))
  have p : LinearMap.ker A ≤ LinearMap.ker l := by
    intro x hx
    change A x=0 at hx
    change A x w=0
    rw [hx]; rfl
  obtain ⟨_,eq⟩ := one_factor h p hl lv
  rw [hv] at eq
  exact ⟨l,hl,eq⟩

/-- Evaluate a bilinear form against each standard vector in its second argument. -/
def rows3 (A : Mat) : Tri →ₗ[B] Tri :=
  (A.flip i).prod ((A.flip j).prod (A.flip k))

theorem eval3 (p : Dual) (y : Tri) :
    p y=p i*y.1 + p j*y.2.1 + p k*y.2.2 := by
  have b : y.1 • i + y.2.1 • j + y.2.2 • k = y := by
    ext <;> simp [i,j,k]
  conv => lhs; rw [← b]
  simp only [map_add,map_smul,smul_eq_mul]
  rw [mul_comm y.1,mul_comm y.2.1,mul_comm y.2.2]

open scoped Classical in
theorem rank_three {A : Mat} (h : Fintype.card (LinearMap.ker A) = 1) :
    ∃ L : Tri ≃ₗ[B] Tri, ∀ x y, A (L x) y=x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2 := by
  have inj : Function.Injective (rows3 A) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have a : A x i=0 := congrArg Prod.fst hx
    have b : A x j=0 := congrArg (fun z : Tri => z.2.1) hx
    have c : A x k=0 := congrArg (fun z : Tri => z.2.2) hx
    have zero : A x=0 := LinearMap.ext fun y => by rw [eval3,a,b,c]; simp
    have ss := Fintype.card_le_one_iff_subsingleton.mp h.le
    exact congrArg Subtype.val (ss.elim (⟨x,zero⟩ : LinearMap.ker A) 0)
  let E := LinearEquiv.ofBijective (rows3 A) ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨E.symm,fun x y => ?_⟩
  rw [eval3]
  change (E (E.symm x)).1*y.1+(E (E.symm x)).2.1*y.2.1+(E (E.symm x)).2.2*y.2.2 = _
  rw [E.apply_symm_apply]

end LeanPool.BinaryThreeWeight.Unrestricted.Four
