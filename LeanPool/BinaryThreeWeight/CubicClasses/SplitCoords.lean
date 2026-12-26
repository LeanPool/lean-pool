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

public import LeanPool.BinaryThreeWeight.CubicClasses.SixForms
import Mathlib.Tactic.Ring

/-! Pick coordinates on the two complementary subgroups of the first slice. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

variable {G : Type} [AddCommGroup G] [Module B G] [Fintype G]

/-- An additive subgroup regarded as a submodule over the two-element field. -/
def binarySpace (H : AddSubgroup G) : Submodule B G where
  carrier := H
  add_mem' := H.add_mem
  zero_mem' := H.zero_mem
  smul_mem' c x hx := by
    rcases bits c with rfl|rfl
    · rw [zero_smul]; exact H.zero_mem
    rw [one_smul]; exact hx

open scoped Classical in
theorem tri_equiv (H : AddSubgroup G) (h : Fintype.card H = 8) :
    Nonempty (Tri ≃ₗ[B] ↥(binarySpace H)) := by
  have h' : Fintype.card (binarySpace H) = 8 :=
    (Fintype.card_congr (show (binarySpace H) ≃ H from Equiv.refl _)).trans h
  have eq : Fintype.card Tri=Fintype.card (binarySpace H) := tri_size.trans h'.symm
  conv at eq => rhs; rw [Module.card_eq_pow_finrank (K := B)]
  rw [Module.card_eq_pow_finrank (K := B),show Fintype.card B=2 from ZMod.card _] at eq
  exact ⟨LinearEquiv.ofFinrankEq _ _
    ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective eq)⟩

open scoped Classical in
theorem split_coords {f : G → ℤ} (h : SmallCubic.Shape f) :
    ∃ (E : Plane ≃ₗ[B] G) (c : G), ∀ z, f (c+E z) = ref z.1 z.2 := by
  obtain ⟨H,K,hH,hK,b,a,d,w⟩ := h
  obtain ⟨L⟩ := tri_equiv H hH
  obtain ⟨R⟩ := tri_equiv K hK
  let E : Plane →ₗ[B] G :=
    ((binarySpace H).subtype.comp L.toLinearMap).coprod
    ((binarySpace K).subtype.comp R.toLinearMap)
  have bij : Function.Bijective E := b.comp (L.prodCongr R).bijective
  refine ⟨LinearEquiv.ofBijective E bij,a.val+d.val,fun z => ?_⟩
  change f (a.val+d.val+((L z.1).val+(R z.2).val)) = _
  rw [add_add_add_comm]
  let u : H := L z.1
  let v : K := R z.2
  have e := w (a+u) (d+v)
  have l : u=0 ↔ z.1=0 := L.map_eq_zero_iff
  have r : v=0 ↔ z.2=0 := R.map_eq_zero_iff
  simp only [add_eq_left,l,r] at e
  exact e.trans (by by_cases x : z.1=0 <;> by_cases y : z.2=0 <;> simp [x,y,ref,pole])

end LeanPool.BinaryThreeWeight.Unrestricted.Four
