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

public import LeanPool.ShortBinaryCodes.Pin32
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Pi

/-! Replacing a specified zero column by a linear functional.  The codes in
one fibre are actual subspaces on the same 32 labels, before any quotient. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pin32
open Sharp32 Sharp32.Orbit32 Sep32
noncomputable section

open scoped Classical in
/-- A marked code above D, with no assumption about the remaining columns. -/
def Over (D C : Space 32) : Prop :=
  (∀ x : C, x ≠ 0 → 12 ≤ wt x.val) ∧ Module.finrank B C = 10 ∧ C.map (clear 0) = D

open scoped Classical in
/-- Replace the value at the marked column, retaining all the other values. -/
def attach (D : Space 32) (f : D →ₗ[B] B) : D →ₗ[B] W where
  toFun x j := if j = 0 then f x else x.val j
  map_add' x y := by funext j; by_cases e : j = 0 <;> simp [e]
  map_smul' c x := by funext j; by_cases e : j = 0 <;> simp [e]

open scoped Classical in
/-- The image after inserting the linear functional in position zero. -/
def extended (D : Space 32) (f : D →ₗ[B] B) : Space 32 := (attach D f).range

open scoped Classical in
@[simp] theorem attach_zero (D : Space 32) (f : D →ₗ[B] B) (x : D) :
    attach D f x 0 = f x := by simp [attach]

open scoped Classical in
theorem attach_other (D : Space 32) (f : D →ₗ[B] B) {j : Fin 32} (h : j ≠ 0) (x : D) :
    attach D f x j = x.val j := by simp [attach,h]

open scoped Classical in
theorem attach_mem (D : Space 32) (f : D →ₗ[B] B) (x : D) :
    attach D f x ∈ extended D f := ⟨x,rfl⟩

open scoped Classical in
theorem clear_attach (D : Space 32) (hz : ∀ x : D, x.val 0 = 0)
    (f : D →ₗ[B] B) (x : D) : clear 0 (attach D f x) = x.val := by
  funext j
  by_cases e : j = 0
  · rw [e,clear_self,hz]
  · rw [clear_other e,attach_other D f e]

theorem extended_clear (D : Space 32) (hz : ∀ x : D, x.val 0 = 0) (f : D →ₗ[B] B) :
    (extended D f).map (clear 0) = D := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    rw [clear_attach D hz]
    exact x.property
  · intro w hw
    let x : D := ⟨w,hw⟩
    exact ⟨_,attach_mem D f x,clear_attach D hz f x⟩

open scoped Classical in
theorem mem_extended_iff (D : Space 32) (hz : ∀ x : D, x.val 0 = 0)
    (f : D →ₗ[B] B) (w : W) :
    w ∈ extended D f ↔ ∃ x : D, clear 0 w = x.val ∧ w 0 = f x := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,clear_attach D hz f x,attach_zero D f x⟩
  · rintro ⟨x,h,h0⟩
    refine ⟨x,?_⟩
    funext j
    by_cases e : j = 0
    · rw [e,attach_zero,h0]
    · rw [attach_other D f e,← h,clear_other e]

open scoped Classical in
theorem attach_injective (D : Space 32) (hz : ∀ x : D, x.val 0 = 0) (f : D →ₗ[B] B) :
    Function.Injective (attach D f) := by
  intro x y e
  apply Subtype.ext
  rw [← clear_attach D hz f x,e,clear_attach D hz]

theorem extended_injective (D : Space 32) (hz : ∀ x : D, x.val 0 = 0) :
    Function.Injective (extended D) := by
  intro f g eq
  apply LinearMap.ext
  intro x
  have m := attach_mem D f x
  rw [eq,mem_extended_iff D hz] at m
  obtain ⟨y,he,hy⟩ := m
  rw [clear_attach D hz] at he
  rw [attach_zero] at hy
  exact hy.trans (congrArg g (Subtype.ext he.symm))

open scoped Classical in
theorem wt_attach (D : Space 32) (hz : ∀ x : D, x.val 0 = 0)
    (f : D →ₗ[B] B) (x : D) :
    wt (attach D f x) = (if f x = 0 then 0 else 1) + wt x.val := by
  have a := wt_puncture 0 (attach D f x)
  rwa [attach_zero,← wt_clear,clear_attach D hz] at a

open scoped Classical in
theorem extended_distance (D : Space 32) (hw : Allowed D) (hz : ∀ x : D, x.val 0 = 0)
    (f : D →ₗ[B] B) : ∀ y : extended D f, y ≠ 0 → 12 ≤ wt y.val := by
  intro y hy
  obtain ⟨x,e⟩ := y.property
  have ne : x ≠ 0 := by
    intro h
    rw [h,map_zero] at e
    exact hy (Subtype.ext e.symm)
  have a := hw x ne
  rw [← e,wt_attach D hz]
  omega

theorem extended_rank (D : Space 32) (hz : ∀ x : D, x.val 0 = 0) (f : D →ₗ[B] B) :
    Module.finrank B (extended D f) = Module.finrank B D :=
  LinearMap.finrank_range_of_inj (attach_injective D hz f)

open scoped Classical in
theorem extended_parity (D : Space 32) (hw : Allowed D) (hz : ∀ x : D, x.val 0 = 0)
    (f : D →ₗ[B] B) : parityAt (extended D f) 0 := by
  rintro _ ⟨x,rfl⟩
  rw [attach_zero,wt_attach D hz]
  have a := parity_of_allowed hw x.val x.property
  by_cases e : f x = 0
  · rw [ite_eq_left e]
    exact iff_of_true e (by omega)
  · rw [ite_eq_right e]
    exact iff_of_false e (by omega)

theorem extended_over (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val 0 = 0) (f : D →ₗ[B] B) : Over D (extended D f) :=
  ⟨extended_distance D hw hz f,(extended_rank D hz f).trans hk,extended_clear D hz f⟩

open scoped Classical in
theorem extended_uncovered (D : Space 32) (hw : Allowed D) (hz : ∀ x : D, x.val 0 = 0)
    (f : D →ₗ[B] B) : uncovered (extended D f) 0 :=
  uncovered_of_parity (extended_parity D hw hz f)

open scoped Classical in
/-- The restriction of clearing is an isomorphism onto its image. -/
theorem clear_equiv (C D : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (he : C.map (clear 0) = D) :
    ∃ e : C ≃ₗ[B] D, ∀ x : C, (e x).val = clear 0 x.val := by
  let a : C →ₗ[B] D := {
    toFun := fun x => ⟨clear 0 x.val,by rw [← he]; exact ⟨x.val,x.property,rfl⟩⟩
    map_add' := fun _ _ => Subtype.ext (map_add (clear 0) _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul (clear 0) _ _) }
  have b : Function.Bijective a := by
    constructor
    · intro x y eq
      exact Subtype.ext (clear_inj C hd 0 _ x.property _ y.property
        (congrArg (fun z : D => z.val) eq))
    · intro y
      have h : y.val ∈ C.map (clear 0) := by rw [he]; exact y.property
      obtain ⟨w,hw,eq⟩ := h
      exact ⟨⟨w,hw⟩,Subtype.ext eq⟩
  exact ⟨LinearEquiv.ofBijective a b,fun _ => rfl⟩

open scoped Classical in
/-- No rank or prescribed distribution is needed for this representation. -/
theorem extended_exists (C D : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (he : C.map (clear 0) = D) : ∃ f : D →ₗ[B] B, extended D f = C := by
  obtain ⟨e,h⟩ := clear_equiv C D hd he
  let f : D →ₗ[B] B := (coordinate C 0).comp e.symm.toLinearMap
  have a (y : D) : attach D f y = (e.symm y).val := by
    have t := h (e.symm y)
    rw [e.apply_symm_apply] at t
    funext j
    by_cases b : j = 0
    · rw [b,attach_zero]
      rfl
    · rw [attach_other D f b,t,clear_other b]
  refine ⟨f,le_antisymm ?_ ?_⟩
  · rintro _ ⟨y,rfl⟩
    rw [a]
    exact (e.symm y).property
  · intro w hw
    let x : C := ⟨w,hw⟩
    exact ⟨e x,(a (e x)).trans (congrArg Subtype.val (e.symm_apply_apply x))⟩

theorem extended_unique (C D : Space 32) (h : Over D C) :
    ∃! f : D →ₗ[B] B, extended D f = C := by
  have hz : ∀ x : D, x.val 0 = 0 := by rw [← h.2.2]; exact zero_clear _ _
  obtain ⟨f,e⟩ := extended_exists C D h.1 h.2.2
  exact ⟨f,e,fun g hg => extended_injective D hz (hg.trans e.symm)⟩

theorem extended_bijective (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val 0 = 0) :
    ∃ e : (D →ₗ[B] B) ≃ {C : Space 32 // Over D C}, ∀ f, (e f).val = extended D f := by
  let q : (D →ₗ[B] B) → {C : Space 32 // Over D C} :=
    fun f => ⟨extended D f,extended_over D hw hk hz f⟩
  have b : Function.Bijective q := by
    constructor
    · intro f g e
      exact extended_injective D hz (congrArg Subtype.val e)
    · rintro ⟨C,h⟩
      obtain ⟨f,eq,_⟩ := extended_unique C D h
      exact ⟨f,Subtype.ext eq⟩
  exact ⟨Equiv.ofBijective q b,fun _ => rfl⟩

open scoped Classical in
theorem form_count (D : Space 32) (hk : Module.finrank B D = 10) :
    Nat.card (D →ₗ[B] B) = 1024 := by
  let : Finite (D →ₗ[B] B) :=
    Finite.of_injective (fun f : D →ₗ[B] B => (f : D → B))
      (fun _ _ h => LinearMap.ext (congrFun h))
  let : Fintype (D →ₗ[B] B) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := B),
    Module.finrank_linearMap_self, hk, ZMod.card]
  decide

open scoped Classical in
theorem extended_count (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val 0 = 0) :
    Nat.card {C : Space 32 // Over D C} = 1024 := by
  obtain ⟨e,_⟩ := extended_bijective D hw hk hz
  rw [← Nat.card_congr e,form_count D hk]

end
end LeanPool.ShortBinaryCodes.General.Pin32
