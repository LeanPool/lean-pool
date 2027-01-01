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

public import LeanPool.BinaryThreeWeight.CubicClasses.TwistSum
import Mathlib.Tactic.Ring

/-! No enumeration of matrices. Kernel sizes and one bit determine the high sums. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight Finset

/-- Space of binary linear functionals on triples. -/
abbrev Dual := Tri →ₗ[B] B

/-- Linear maps from triples to their dual, encoding bilinear terms. -/
abbrev Mat := Tri →ₗ[B] Dual

open scoped Classical in
theorem tri_size : Fintype.card Tri = 8 := by
  simp [Tri,Fintype.card_prod,B,ZMod.card]

open scoped Classical in
theorem sizes (A : Mat) :
    let n := Fintype.card (LinearMap.ker A)
    n=1 ∨ n=2 ∨ n=4 ∨ n=8 := by
  have d : Nat.card (LinearMap.ker A) ∣ Nat.card Tri :=
    (LinearMap.ker A).toAddSubgroup.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,tri_size] at d
  have f : ∀ k : Fin 9, k.val ∣ 8 → k.val=1 ∨ k.val=2 ∨ k.val=4 ∨ k.val=8 := by decide
  exact f ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d

open scoped Classical in
theorem form_ker {l : Dual} (e : l ≠ 0) : Fintype.card (LinearMap.ker l) = 4 := by
  have h := char_sum l
  rw [ite_eq_right e] at h
  have eq (x : Tri) : bitSign (l x) = (if x ∈ LinearMap.ker l then 2 else 0) - 1 := by
    by_cases t : l x = 0 <;> simp [bitSign,LinearMap.mem_ker,t]
  simp only [eq,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,card_univ,tri_size] at h
  rw [Fintype.card_subtype]
  omega

open scoped Classical in
theorem small {A : Mat} {l m : Dual} (hl : l ≠ 0) (hm : m ≠ 0)
    (e : LinearMap.ker A ≤ LinearMap.ker l) {v : Tri} (hv : A v = m) (lv : l v = 0) :
    Fintype.card (LinearMap.ker A) < 4 := by
  rw [← form_ker hl]
  refine Fintype.card_lt_of_injective_not_surjective _ (Submodule.inclusion_injective e) ?_
  intro surj
  obtain ⟨x,h⟩ := surj (⟨v,lv⟩ : LinearMap.ker l)
  have t : x.val=v := congrArg Subtype.val h
  exact hm (hv.symm.trans (t ▸ (show A x.val=0 from x.property)))

open scoped Classical in
/-- Sum after twisting the two signs by a bilinear form and two linear terms. -/
noncomputable def raw (A : Mat) (l m : Dual) : ℤ :=
  ∑ x, ∑ y, pole x * pole y * bitSign (A x y + (l x + m y))

/-- A signed sum of magnitude 20, 28 or 36. -/
def high (v : ℤ) : Prop := v=36 ∨ v= -36 ∨ v=28 ∨ v= -28 ∨ v=20 ∨ v= -20

open scoped Classical in
/-- Kernel sizes and linear offsets associated with the possible large sums. -/
def table (A : Mat) (l m : Dual) (v : Tri) (r : ℤ) : Prop :=
  let n := Fintype.card (LinearMap.ker A)
  (r=36 ∧ n=8 ∧ l=0 ∧ m=0) ∨
  (r= -28 ∧ n=4 ∧ l≠0 ∧ m≠0 ∧ l v=1) ∨
  (r=20 ∧ n=4 ∧ ((l=0 ∧ m≠0) ∨ (l≠0 ∧ m=0))) ∨
  (r=20 ∧ n=2 ∧ l≠0 ∧ m≠0 ∧ l v=0) ∨
  (r= -20 ∧ n=1 ∧ l=0 ∧ m=0)

open scoped Classical in
theorem high_table (A : Mat) (l m : Dual) (h : high (raw A l m)) :
    ∃ v, A v=m ∧ LinearMap.ker A ≤ LinearMap.ker l ∧ table A l m v (raw A l m) := by
  have eq := fibre_sum A l m
  rw [tri_size] at eq
  change raw A l m = _ at eq
  unfold high at h
  generalize raw A l m = r at h eq ⊢
  have nz : (∑ x, if A x=m then bitSign (l x) else 0) ≠ 0 := by
    intro bad
    rw [bad] at eq
    by_cases ll : l=0
    · by_cases mm : m=0
      · have inc : LinearMap.ker A ≤ LinearMap.ker l := by rw [ll]; simp
        rw [fibre_bias A l m 0 ((map_zero A).trans mm.symm),ite_eq_left inc,
          map_zero,show bitSign 0=1 by rfl,one_mul] at bad
        have : 0 < Fintype.card (LinearMap.ker A) := Fintype.card_pos
        omega
      rw [ite_eq_left ll,ite_eq_right mm] at eq
      omega
    rw [ite_eq_right ll] at eq
    split_ifs at eq <;> omega
  obtain ⟨v,hv⟩ : ∃ v, A v=m := by
    by_contra! no
    exact nz (by simp [no])
  rw [fibre_bias A l m v hv] at nz eq
  have inc : LinearMap.ker A ≤ LinearMap.ker l := by
    by_contra no
    exact nz (by rw [ite_eq_right no,mul_zero])
  rw [ite_eq_left inc] at eq
  clear nz
  refine ⟨v,hv,inc,?_⟩
  have n := sizes A
  dsimp only at n
  unfold table
  by_cases a : l=0
  · rw [a] at eq ⊢
    by_cases b : m=0 <;> simp [b,bitSign] at eq n ⊢ <;> omega
  by_cases b : m=0
  · have z : l v=0 := inc (show v ∈ LinearMap.ker A from hv.trans b)
    simp [a,b,z,bitSign] at eq n ⊢
    omega
  rcases (by decide : ∀ x : B, x=0 ∨ x=1) (l v) with z|z
  · have t := small a b inc hv z
    simp at t
    simp [a,b,z,bitSign] at eq n ⊢
    omega
  simp [a,b,z,bitSign] at eq n ⊢
  omega

end LeanPool.BinaryThreeWeight.Unrestricted.Four
