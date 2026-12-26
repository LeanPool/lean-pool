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
public import LeanPool.BinaryThreeWeight.Certificate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The six signed templates and the orientation of the affine witnesses. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

/-- The six-dimensional section together with two tag bits and a direction bit. -/
abbrev Chart := Plane × B × B × B

/-- Sign on nine coordinates obtained by assembling the three prescribed sections and their
fourth companion. -/
noncomputable def entry (n : Template) (z : Chart) : ℤ :=
  let f := ref z.1.1 z.1.2
  let g := middle n z.1
  let h := lastSlice n z.1
  if z.2.1 = 0 then
    if z.2.2.1 = 0 then f*g*h*bitSign z.2.2.2 else g
  else if z.2.2.1=0 then f else h

/-- The four allowed indices in the catalogue of eight representatives. -/
def topFour (n : Fin 8) : Prop := n=0 ∨ n=1 ∨ n=4 ∨ n=5

/-- An invertible affine map identifies this template with a listed sign. -/
def identified (n : Template) : Prop :=
  ∃ (i : Fin 8) (E : Chart ≃ₗ[B] V) (b : V), topFour i ∧
    ∀ z, entry n z=representative i (E z+b)

theorem identify (n : Template) (i : Fin 8) (b : V) (hi : topFour i)
    (f : Chart → V) (a : ∀ x y, f (x + y) = f x + f y)
    (inj : ∀ x, number (f x) = 0 → x = 0)
    (val : ∀ x, entry n x = representative i (f x + b)) : identified n := by
  have z : f 0=0 := by
    have e := a 0 0
    rw [add_zero,twice] at e
    exact e
  let L : Chart →ₗ[B] V := {
    toFun := f
    map_add' := a
    map_smul' := by intro r x; rcases bits r with rfl|rfl <;> simp [z] }
  have hl : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    apply inj
    change f x=0 at hx
    rw [hx]; rfl
  have eq : Fintype.card Chart = Fintype.card V := by
    rw [card]
    simp [Chart,Plane,Tri,B,Fintype.card_prod,ZMod.card]
  exact ⟨i,LinearEquiv.ofBijective L ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hl,eq⟩),b,hi,val⟩

theorem from_chart {g : V → ℤ} {n : Template} (h : identified n)
    (L : Chart ≃ₗ[B] V) (a : V) (eq : ∀ z, g (L z + a) = entry n z) :
    ∃ (i : Fin 8) (e : Unrestricted.Change) (w : V), topFour i ∧
      ∀ x, g (e (x+w))=representative i x := by
  obtain ⟨i,E,b,h4,r⟩ := h
  let e := E.symm.trans L
  refine ⟨i,e,b+e.symm a,h4,fun x => ?_⟩
  rw [← add_assoc,map_add,e.apply_symm_apply]
  change g (L (E.symm (x+b))+a) = _
  rw [eq,r,E.apply_symm_apply,add_assoc,twice,add_zero]

end LeanPool.BinaryThreeWeight.Unrestricted.Four
