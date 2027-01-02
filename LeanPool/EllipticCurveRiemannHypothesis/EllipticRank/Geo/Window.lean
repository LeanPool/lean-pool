/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Console

/-! # Projections and views onto windows -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

open scoped Classical in
/-- Slot mask projector. -/
def proj (P : Window p) := a.chip ★(diag P)

open scoped Classical in
/-- Associated subobject; preserves intersections/unions as meet/join. -/
def view (P : Window p) := (a.proj P).range

open scoped Classical in
@[legal] theorem legal_proj : Legal a.proj := by unfold proj; legal
open scoped Classical in
@[legal] theorem legal_view : Legal a.view := by unfold view; legal

variable {P Q R : Window p} {x : V.El ⊤}

open scoped Classical in
theorem proj_top (h : ★(∀ i, P i)) : a.proj P = .id V :=
  a.chip_identity (by standardize with h; exact diag.identity _ h)

open scoped Classical in
theorem proj_bot (h : ★(∀ i, ¬ P i)) : a.proj P = 0 :=
  a.chip_zero (by standardize with h; exact diag.zero _ h)

open scoped Classical in
theorem proj_mul (h : ★(∀ i, R i ↔ P i ∧ Q i)) :
    a.proj R = (a.proj P).comp (a.proj Q) := by
  apply a.chip_mul
  standardize with h
  exact ⟨diag.scalar _,diag.scalar _,(diag.mul h).symm⟩

open scoped Classical in
theorem proj_add (h : ★(∀ i, R i ↔ P i ∨ Q i)) (d : ★(∀ i, P i → ¬ Q i)) :
    a.proj R = a.proj P + a.proj Q := by
  apply a.chip_add
  standardize with h d
  exact ⟨diag.scalar _,diag.scalar _,diag.scalar _,diag.add h d⟩

open scoped Classical in
@[simp] theorem proj_proj (P : Window p) (x : V.El ⊤) :
    a.proj P (a.proj P x) = a.proj P x :=
  (Hom.comp_apply ..).symm.trans (Hom.congr (a.proj_mul (by standardize; simp)).symm x)

open scoped Classical in
theorem proj_mem (P) (x : V.El ⊤) : a.proj P x ∈ₕ a.view P := Hom.apply_mem_range ..

open scoped Classical in
theorem mem_view : x ∈ₕ a.view P ↔ a.proj P x = x := by
  rw [view,Hom.mem_range]
  constructor
  · rintro ⟨y,rfl⟩; simp
  · exact fun h => ⟨x,h⟩

open scoped Classical in
theorem view_top (h : ★(∀ i, P i)) : a.view P = ⊤ := by
  ext; simp [a.mem_view,a.proj_top h]

open scoped Classical in
theorem view_bot (h : ★(∀ i, ¬ P i)) : a.view P = ⊥ := by
  ext; simp [a.mem_view,a.proj_bot h,eq_comm]

open scoped Classical in
theorem view_mono (h : ★(∀ i, P i → Q i)) : a.view P ≤ a.view Q := by
  have f : a.proj P = (a.proj Q).comp (a.proj P) := by
    apply a.proj_mul
    standardize with h
    exact fun i => ⟨fun p => ⟨h i p,p⟩,And.right⟩
  rw [Sub.le_iff]
  intro x hx
  replace hx := a.mem_view.mp hx
  exact a.mem_view.mpr (by simpa [hx] using Hom.congr f.symm x)

open scoped Classical in
theorem view_inf (h : ★(∀ i, R i ↔ P i ∧ Q i)) : a.view R = a.view P ⊓ a.view Q := by
  apply le_antisymm
  · exact le_inf
      (a.view_mono (by standardize with h; exact fun i g => ((h i).mp g).1))
      (a.view_mono (by standardize with h; exact fun i g => ((h i).mp g).2))
  · rw [Sub.le_iff]
    simp only [Sub.mem_inf,a.mem_view,a.proj_mul h,Hom.comp_apply]
    rintro x ⟨hx,g⟩
    rw [g,hx]

open scoped Classical in
theorem view_sup (h : ★(∀ i, R i ↔ P i ∨ Q i)) : a.view R = a.view P ⊔ a.view Q := by
  refine le_antisymm ?_ (sup_le
    (a.view_mono (by standardize with h; exact fun i g => (h i).mpr (.inl g)))
    (a.view_mono (by standardize with h; exact fun i g => (h i).mpr (.inr g))))
  let U : Window p := ★(fun i => Q i ∧ ¬ P i)
  have e : a.proj R = a.proj P + a.proj U := by
    apply a.proj_add <;> unfold U <;> standardize with h
    · intro i; rw [h]; tauto
    · tauto
  have l : a.view U ≤ a.view Q := a.view_mono (by unfold U; standardize; exact fun _ => And.left)
  rw [Sub.le_iff]
  intro x hx
  rw [←a.mem_view.mp hx,e,Hom.add_apply,Sub.mem_sup]
  exact ⟨_,a.proj_mem P x,_,Sub.le_iff.mp l (a.proj_mem U x),rfl⟩

open scoped Classical in
theorem view_disj (h : ★(∀ i, P i → ¬ Q i)) : a.view P ⊓ a.view Q = ⊥ := by
  rw [← a.view_inf (R := ★(fun i => P i ∧ Q i)) (by standardize; simp)]
  exact a.view_bot (by standardize with h; tauto)

open scoped Classical in
theorem dim_add (h : ★(∀ i, R i ↔ P i ∨ Q i)) (d : ★(∀ i, P i → ¬ Q i)) :
    (a.view R).dim = (a.view P).dim + (a.view Q).dim := by
  rw [a.view_sup h, ← Sub.dim_inf_add_sup, a.view_disj d, Sub.dim_bot, zero_add]

open scoped Classical in
theorem view_not (h : ★(∀ i, Q i ↔ ¬ P i)) : a.view Q = (a.proj P).ker := by
  have e : a.proj P + a.proj Q = Hom.id V := by
    rw [← a.proj_add (R:=★(fun _ => True))
      (by standardize with h; intro i; rw [h]; tauto)
      (by standardize with h; intro i; rw [h]; tauto)]
    exact a.proj_top (by standardize; simp)
  ext x
  have g : a.proj P x + a.proj Q x = x := by simpa using Hom.congr e x
  rw [a.mem_view,Hom.mem_ker]
  exact ⟨fun k => add_eq_right.mp (by simpa only [k] using g),fun k => by simpa [k] using g⟩

open scoped Classical in
theorem mem_not (h : ★(∀ i, Q i ↔ ¬ P i)) : x ∈ₕ a.view Q ↔ a.proj P x = 0 := by
  rw [a.view_not h,Hom.mem_ker]

end Console
end OAI.NumberTheory.EllipticRank.Geo
