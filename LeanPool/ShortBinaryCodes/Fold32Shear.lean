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

public import LeanPool.ShortBinaryCodes.Fold32Cross

/-!
Adding one coordinate to another in a binary word changes its
weight by at most one. The transformation used here is linear,
but is not a coordinate permutation.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Fold32
open Sharp32 Pin32
noncomputable section

/-- A binary word with 32 coordinates. -/
private abbrev Word32 := Fin 32 → ZMod 2

open scoped Classical in
/-- Add the entry in position j to the entry in position i. -/
def shear (i j : Fin 32) : (Fin 32 → ZMod 2) →ₗ[ZMod 2] (Fin 32 → ZMod 2) where
  toFun w k := if k = i then w i + w j else w k
  map_add' x y := by
    funext k
    by_cases e : k = i
    · simp [e]
      ac_rfl
    · simp [e]
  map_smul' a x := by
    funext k
    by_cases e : k = i <;> simp [e,mul_add]

variable {i j : Fin 32} {C : Space 32}

private theorem entry (w : Word32) : shear i j w i = w i + w j := by
  simp [shear]

open scoped Classical in
private theorem other {k : Fin 32} (h : k ≠ i) (w : Word32) :
    shear i j w k = w k := by simp [shear,h]

open scoped Classical in
private theorem injective (h : i ≠ j) : Function.Injective (shear i j) := by
  intro u v eq
  have je := congrFun eq j
  rw [other h.symm,other h.symm] at je
  funext k
  by_cases ki : k = i
  · subst k
    have e := congrFun eq i
    rw [entry,entry,je] at e
    exact add_right_cancel e
  · have e := congrFun eq k
    rwa [other ki,other ki] at e

open scoped Classical in
theorem shear_rank (C : Space 32) (h : i ≠ j) :
    Module.finrank (ZMod 2) (C.map (shear i j)) = Module.finrank (ZMod 2) C := by
  have inj : Function.Injective ((shear i j).comp C.subtype) :=
    fun _ _ eq => Subtype.ext (injective h eq)
  have rank := (LinearEquiv.ofInjective _ inj).finrank_eq.symm
  rwa [LinearMap.range_comp,Submodule.range_subtype] at rank

open scoped Classical in
private theorem weight_formula (i j : Fin 32) (w : Word32) :
    wt (shear i j w) = (if w i + w j = 0 then 0 else 1) + wt (puncture i w) := by
  have punct : puncture i (shear i j w) = puncture i w := by
    funext k
    exact other (Fin.succAbove_ne i k) w
  rw [wt_puncture i (shear i j w),entry,punct]

open scoped Classical in
theorem shear_parity (hw : Allowed C) (ij : i ≠ j) :
    IsParity (C.map (shear i j)) j := by
  rintro _ ⟨w,hwc,rfl⟩
  have ev := parity_of_allowed hw w hwc
  rw [other ij.symm,weight_formula]
  rw [wt_puncture i w] at ev
  by_cases e : w j = 0
  · simpa [e] using ev
  · have flip : w i + w j = 0 ↔ w i ≠ 0 :=
      (by decide : ∀ a b : ZMod 2, b ≠ 0 → (a + b = 0 ↔ a ≠ 0)) (w i) (w j) e
    rw [iff_false_intro e, false_iff]
    by_cases z : w i = 0
    · rw [ite_eq_left z] at ev
      rw [ite_eq_right (mt flip.mp (not_not.mpr z))]
      omega
    · rw [ite_eq_right z] at ev
      rw [ite_eq_left (flip.mpr z)]
      omega

/-- View the image of the chosen word as an element of the transformed code. -/
private def mapped (C : Space 32) (i j : Fin 32) (x : C) : C.map (shear i j) :=
  ⟨_,x.val,x.property,rfl⟩

open scoped Classical in
theorem shear_projective (pr : Projective C) (ij : i ≠ j)
    (fresh : ∀ k : Fin 32, ∃ y : C, y.val i + y.val j ≠ y.val k) :
    Projective (C.map (shear i j)) := by
  constructor
  · intro k
    by_cases ki : k = i
    · subst k
      obtain ⟨x,hx⟩ := pr.2 i j ij
      refine ⟨mapped C i j x,?_⟩
      change shear i j x.val i ≠ 0
      rw [entry]
      exact (by decide : ∀ a b : ZMod 2, a ≠ b → a+b ≠ 0) _ _ hx
    · obtain ⟨x,hx⟩ := pr.1 k
      refine ⟨mapped C i j x,?_⟩
      change shear i j x.val k ≠ 0
      rwa [other ki]
  · intro a b ne
    by_cases ai : a = i
    · subst a
      obtain ⟨x,hx⟩ := fresh b
      refine ⟨mapped C i j x,?_⟩
      change shear i j x.val i ≠ shear i j x.val b
      rwa [entry,other ne.symm]
    by_cases bi : b = i
    · subst b
      obtain ⟨x,hx⟩ := fresh a
      refine ⟨mapped C i j x,?_⟩
      change shear i j x.val a ≠ shear i j x.val i
      rw [other ai,entry]
      exact hx.symm
    · obtain ⟨x,hx⟩ := pr.2 a b ne
      refine ⟨mapped C i j x,?_⟩
      change shear i j x.val a ≠ shear i j x.val b
      rwa [other ai,other bi]

open scoped Classical in
theorem shear_lower (hw : Allowed C) (i j : Fin 32) :
    ∀ x : C.map (shear i j), x ≠ 0 → 11 ≤ wt x.val := by
  rintro ⟨_,w,hwc,rfl⟩ ne
  have nzw : (⟨w,hwc⟩ : C) ≠ 0 := by
    intro e
    have eq : w = 0 := congrArg (fun z : C => z.val) e
    exact ne (Subtype.ext (by change shear i j w = 0; rw [eq,map_zero]))
  have h : wt w = 12 ∨ wt w = 16 ∨ wt w = 20 := hw _ nzw
  change 11 ≤ wt (shear i j w)
  rw [weight_formula]
  have t := wt_puncture i w
  split_ifs at t ⊢ <;> omega

open scoped Classical in
theorem shear_drop (w : C) (h : wt w.val = 12) (a : w.val i ≠ 0) (b : w.val j ≠ 0) :
    ∃ y : C.map (shear i j), wt y.val = 11 := by
  have cancel : w.val i + w.val j = 0 :=
    (by decide : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u+v=0) _ _ a b
  have t := wt_puncture i w.val
  rw [ite_eq_right a] at t
  refine ⟨mapped C i j w,?_⟩
  change wt (shear i j w.val) = 11
  rw [weight_formula,ite_eq_left cancel]
  omega

end
end LeanPool.ShortBinaryCodes.General.Fold32
