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

public import LeanPool.BinaryThreeWeight.CubicClasses.OtherRanks

/-! Record the actual signed shapes and the allowable changes on the two axes. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

open scoped Classical in
/-- Negative product of the two signs that are positive exactly at zero. -/
noncomputable def ref (x y : Tri) := -(pole x * pole y)

open scoped Classical in
/-- Product of the two signs twisted by the exponent uv + u + v. -/
noncomputable def both (x y : Tri) (u v : B) :=
  pole x * pole y * bitSign (u*v+(u+v))

open scoped Classical in
/-- Three diagonal forms for the section of sum −20. -/
noncomputable def diag (r : Fin 3) (x y : Tri) : ℤ :=
  match r with
  | 0 => -(pole x * pole y * bitSign (x.1*y.1+x.1))
  | 1 => -(pole x * pole y * bitSign (x.1*y.1+x.2.1*y.2.1+(x.1+y.2.1)))
  | 2 => pole x * pole y * bitSign (x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2)

/-- The six-dimensional section as a product of two three-dimensional factors. -/
abbrev Plane := Tri × Tri

/-- A linear automorphism of the six-dimensional section. -/
abbrev Change := Plane ≃ₗ[B] Plane

/-- The linear change preserves the reference sign on the section. -/
def keeps (e : Change) : Prop := ∀ z, ref (e z).1 (e z).2 = ref z.1 z.2

/-- Apply independent linear coordinate changes on the two factors. -/
def axes (L R : Tri ≃ₗ[B] Tri) : Change := LinearEquiv.prodCongr L R

/-- Exchange the two factors before applying their coordinate changes. -/
def swapAxes (L R : Tri ≃ₗ[B] Tri) : Change :=
  (LinearEquiv.prodComm B Tri Tri).trans (axes L R)

theorem keep_axes (L R : Tri ≃ₗ[B] Tri) : keeps (axes L R) := by
  intro z
  change -(pole (L z.1) * pole (R z.2)) = _
  rw [keep_pole,keep_pole]; rfl

theorem keep_swap (L R : Tri ≃ₗ[B] Tri) : keeps (swapAxes L R) := by
  intro z
  change -(pole (L z.2) * pole (R z.1)) = _
  rw [keep_pole,keep_pole,mul_comm]; rfl

/-- First coordinate as a binary linear functional. -/
def coord1 : Dual := LinearMap.fst B B (B × B)

/-- Second coordinate as a binary linear functional. -/
def coord2 : Dual := (LinearMap.fst B B B).comp (LinearMap.snd B B (B × B))

open scoped Classical in
theorem coord1_ne : coord1≠0 :=
  fun h => one_ne_zero (show (1:B)=0 from DFunLike.congr_fun h i)

open scoped Classical in
theorem coord2_ne : coord2≠0 :=
  fun h => one_ne_zero (show (1:B)=0 from DFunLike.congr_fun h j)

open scoped Classical in
theorem coord_ne : coord1≠coord2 :=
  fun h => one_ne_zero (show (1:B)=0 from DFunLike.congr_fun h i)

open scoped Classical in
theorem single {p : Dual} (hp : p ≠ 0) : ∃ L : Tri ≃ₗ[B] Tri, ∀ x, p (L x)=x.1 := by
  obtain ⟨q,hq,d⟩ : ∃ q : Dual, q≠0 ∧ p≠q := by
    by_cases e : p = coord1
    · exact ⟨coord2,coord2_ne,e ▸ coord_ne⟩
    · exact ⟨coord1,coord1_ne,e⟩
  obtain ⟨L,hL⟩ := pair_frame hp hq d
  exact ⟨L,fun x => (hL x).1⟩

open scoped Classical in
/-- Translate both arguments of the twist by fixed triples. -/
noncomputable def shifted (q : Plane → ℤ) (a b : Tri) (z : Plane) :=
  twist q (z.1+a) (z.2+b)

theorem sign_options (c : B) : bitSign c=1 ∨ bitSign c= -1 :=
  (by decide : ∀ z : B, bitSign z=1 ∨ bitSign z= -1) c

open scoped Classical in
theorem shape36 {q : Plane → ℤ} (quad : IsQuad q) (pm : IsSign q) (t : total q = -36) :
    ∃ a b, ∀ z, shifted q a b z=ref z.1 z.2 := by
  obtain ⟨a,b,l,m,c,A,v,e,_,_,ty,hs⟩ := five_types quad pm (.inl t)
  have s := sign_options c
  rw [t] at hs
  have val : Fintype.card (LinearMap.ker A)=8 ∧ l=0 ∧ m=0 ∧ bitSign c= -1 := by
    unfold table at ty
    rcases s with s|s <;> rw [s] at hs <;> rcases ty with h|h|h|h|h <;> grind
  obtain ⟨n,rfl,rfl,hc⟩ := val
  refine ⟨a,b,fun z => ?_⟩
  simp [shifted,e,rank_zero n,hc,ref]

open scoped Classical in
theorem shape28 {q : Plane → ℤ} (quad : IsQuad q) (pm : IsSign q) (t : total q = -28) :
    ∃ (a b : Tri) (l m : Dual), l≠0 ∧ m≠0 ∧
      ∀ z, shifted q a b z=both z.1 z.2 (l z.1) (m z.2) := by
  obtain ⟨a,b,l,m,c,A,v,e,hv,inc,ty,hs⟩ := five_types quad pm (.inr (.inl t))
  rw [t] at hs
  have val : Fintype.card (LinearMap.ker A)=4 ∧ l≠0 ∧ m≠0 ∧ l v=1 ∧ bitSign c=1 := by
    unfold table at ty
    rcases sign_options c with s|s <;> rw [s] at hs <;> rcases ty with h|h|h|h|h <;> grind
  obtain ⟨n,hl,hm,lv,hc⟩ := val
  obtain ⟨_,w⟩ := one_factor n inc hl lv
  rw [hv] at w
  refine ⟨a,b,l,m,hl,hm,fun z => ?_⟩
  rw [shifted,e,w,← add_assoc,sign_mul _ c,hc,mul_one]
  rfl

end LeanPool.BinaryThreeWeight.Unrestricted.Four
