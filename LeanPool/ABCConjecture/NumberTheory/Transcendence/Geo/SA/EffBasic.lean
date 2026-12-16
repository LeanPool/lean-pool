/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.EffBaseStep

/-! # Operations on effective semialgebraic descriptions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Geo SACode

namespace esa
/-! ## Functions -/

@[effect] theorem comp :
    Can (ECODE X Y Z, SAINPUT f : Y → Z, SAINPUT g : X → Y, esa (f ∘ g)) := by
  eff_intro X _ Y _ Z _ f _ g _
  eff_change esa (fun x => f (g x))
  esa_eff

@[effect] theorem id_fn :
    Can (ECODE X Y, SAINPUT f : X → Y, esa (fun x => id (f x))) := by
  eff_intro X _ Y _ f _
  eff_change esa f
  eff

@[effect] theorem map_app :
    Can (ECODE X Y Z, ALL [SACoord Y] [SACoord Z], INPUT f : SAMap Y Z,
      SAINPUT g : X → Y, esa (fun x => f (g x))) := by
  eff_intro X _ Y _ Z _ _ _ f g _
  eff_have := ofMap Y Z f
  · eff
  esa_eff

/-- By definition of the representation this is equivalent to `esa f`. -/
theorem real_graph :
    Can (ECODE X, ALL f : X → ℝ, esa (fun z : X × ℝ => f z.1 = z.2) ⟶ₑ esa f) := by
  eff_intro X _ f _
  eff_apply mk
  eff_intro _
  eff_change eraw (fun z : X × ℝ => f z.1 = z.2)
  eff_apply ESABase.raw
  eff

/-! ## Logic -/

@[effect] theorem disj :
    Can (ECODE X, SAINPUT p q : X → Prop, esa (fun x => p x ∨ q x)) := by
  eff_intro X _ p _ q _
  esa_via fun x => ¬ (¬ p x ∧ ¬ q x)
  · esa_eff
  · ext; tauto

@[effect] theorem imp :
    Can (ECODE X, SAINPUT p q : X → Prop, esa (fun x => p x → q x)) := by
  eff_intro X _ p _ q _
  esa_via fun x => ¬ p x ∨ q x
  · esa_eff
  · ext; tauto

@[effect] theorem iff :
    Can (ECODE X, SAINPUT p q : X → Prop, esa (fun x => p x ↔ q x)) := by
  eff_intro X _ p _ q _
  esa_via fun x => (p x → q x) ∧ (q x → p x)
  · esa_eff
  · ext; tauto

@[effect] theorem bot : Can (esaC False) := by
  esa_via (¬ True)
  · esa_eff
  · simp

@[effect 700] theorem of_decide :
    Can (ECODE X, INPUT p : Prop, esa (fun _ : X => p)) := by
  eff_intro X _ p
  eff_cases h : p
  · eff
  · rw [eq_true h]
    esa_eff
  · rw [eq_false h]
    esa_eff

theorem extend_pred :
    Can (ECODE X, ALL p : X → Prop, SAINPUT q : Subtype p → Prop,
      SOME r : X → Prop, ensureE (∀ z : Subtype p, r z.val ↔ q z) (esa r)) := by
  eff_intro X _ p q _
  eff_obtain g hg := ESABase.raw (Subtype p) q
  · eff
  eff_use fun x => g.eval (@eval X _ x)
  eff_split
  · eff_apply ESABase.of_raw
    eff_use g
    · eff
    · exact fun _ => Iff.rfl
  · exact hg

@[effect] theorem exists_proof :
    Can (ECODE X, SAINPUT p : X → Prop, ALL q : ∀ x, p x → Prop,
      esa (fun z : Subtype p => q z.val z.property) ⟶ₑ esa (fun x => ∃ h, q x h)) := by
  eff_intro X _ p _ q _
  eff_obtain r hr := extend_pred X p (fun z => q z.val z.property)
  · eff
  esa_via fun x => p x ∧ r x
  · esa_eff
  · ext x
    exact ⟨fun ⟨h,hrx⟩ => ⟨h,(hr ⟨x,h⟩).mp hrx⟩,
      fun ⟨h,hq⟩ => ⟨h,(hr ⟨x,h⟩).mpr hq⟩⟩

@[effect 970] theorem forall_proof :
    Can (ECODE X, SAINPUT p : X → Prop, ALL q : ∀ x, p x → Prop,
      esa (fun z : Subtype p => q z.val z.property) ⟶ₑ esa (fun x => ∀ h, q x h)) := by
  eff_intro X _ p _ q _
  esa_via fun x => ¬ ∃ h, ¬ q x h
  · esa_eff
  · simp

@[effect] theorem forall_real :
    Can (ECODE X, ALL q : X → ℝ → Prop,
      esa (fun z : X × ℝ => q z.1 z.2) ⟶ₑ esa (fun x => ∀ y, q x y)) := by
  eff_intro X _ q _
  esa_via fun x => ¬ ∃ y, ¬ q x y
  · esa_eff
  · simp

@[effect] theorem real_le :
    Can (ECODE X, SAINPUT f g : X → ℝ, esa (fun x => f x ≤ g x)) := by
  eff_intro X _ f _ g _
  esa_via fun x => ¬ g x < f x
  · esa_eff
  · simp

@[effect] theorem real_eq :
    Can (ECODE X, SAINPUT f g : X → ℝ, esa (fun x => f x = g x)) := by
  eff_intro X _ f _ g _
  esa_via fun x => f x ≤ g x ∧ g x ≤ f x
  · esa_eff
  · ext; exact le_antisymm_iff.symm

@[effect] theorem ne :
    Can (ECODE X, ALL (Y : Type) (f g : X → Y),
      esa (fun x => f x = g x) ⟶ₑ esa (fun x => f x ≠ g x)) := by
  unfold Ne
  esa_eff

/-! ## Conditional functions -/

theorem split :
    Can (ECODE X Y, SAINPUT p : X → Prop, ALL f : X → Y,
      esa (fun z : Subtype p => f z.val) ⟶ₑ
      esa (fun z : {x // ¬ p x} => f z.val) ⟶ₑ esa f) := by
  eff_intro X _ Y _ p _ f _ _
  let g : Subtype p → Y := fun z => f z.val
  let h : {x // ¬ p x} → Y := fun z => f z.val
  eff_have : esa g
  · unfold g
    eff
  eff_have : esa h
  · unfold h
    eff
  eff_apply of_eval
  eff_intro q
  eff_apply real_graph
  esa_via fun z => (∃ hp : p z.1, eval (g ⟨z.1,hp⟩) q = z.2) ∨
    ∃ hp : ¬ p z.1, eval (h ⟨z.1,hp⟩) q = z.2
  · esa_eff
  · ext z
    unfold g h
    by_cases hp : p z.1 <;> simp [hp]

@[effect] theorem dif :
    Can (ECODE X Y, SAINPUT p : X → Prop,
      ALL (f : ∀ x, p x → Y) (g : ∀ x, ¬ p x → Y) [DecidablePred p],
      esa (fun z : Subtype p => f z.val z.property) ⟶ₑ
      esa (fun z : {x // ¬ p x} => g z.val z.property) ⟶ₑ
      esa (fun x => dite (p x) (f x) (g x))) := by
  eff_intro X _ Y _ p _ f g _ _ _
  eff_apply split X Y p
  · eff
  · esa_via fun z => f z.val z.property
    · eff
    · funext z; exact (dite_eq_left z.property).symm
  · esa_via fun z => g z.val z.property
    · eff
    · funext z; exact (dite_eq_right z.property).symm

@[effect] theorem cond :
    Can (ECODE X Y, SAINPUT p : X → Prop, SAINPUT f g : X → Y,
      ALL [DecidablePred p], esa (fun x => if p x then f x else g x)) := by
  eff_intro X _ Y _ p _ f _ g _ _
  eff_change esa (fun x => if _ : p x then f x else g x)
  esa_eff

end esa

/-! ## Equality and quantification -/

/-- Semialgebraic description of equality. -/
def saEq (X : Type) [SACode X] := boxE[esa (fun z : X × X => z.1 = z.2)]

/-- Projection over X. -/
def saQuant (X : Type) [SACode X] := boxE[
  ECODE D, SAINPUT p : D × X → Prop,
  esa (fun d => ∃ x, p (d,x))]

namespace esa
@[effect 900] theorem eq :
    Can (ECODE D X, saEq X ⟶ₑ SAINPUT f g : D → X,
      esa (fun d => f d = g d)) := by
  eff_intro D _ X _ h f _ g _
  eff_unbox at h
  esa_eff

@[effect 900] theorem ex :
    Can (ECODE D X, saQuant X ⟶ₑ ALL p : D → X → Prop,
      esa (fun z : D × X => p z.1 z.2) ⟶ₑ esa (fun d => ∃ x, p d x)) := by
  eff_intro D _ X _ h p _
  eff_unbox at h
  eff_apply h D (fun z => p z.1 z.2)
  eff

@[effect 900] theorem all :
    Can (ECODE D X, saQuant X ⟶ₑ ALL p : D → X → Prop,
      esa (fun z : D × X => p z.1 z.2) ⟶ₑ esa (fun d => ∀ x, p d x)) := by
  eff_intro D _ X _ _ p _
  esa_via fun d => ¬ ∃ x, ¬ p d x
  · esa_eff
  · simp

/-- Build an esa map via a binary predicate defining its graph. -/
theorem via_graph :
    Can (ECODE D X, saQuant X ⟶ₑ ALL (f : D → X) (p : D → X → Prop),
      esa (fun z : D × X => p z.1 z.2) ⟶ₑ
      ALL _h : ∀ d x, p d x ↔ f d = x,
      esa f) := by
  eff_intro D _ X _ _ f p _ h
  eff_apply of_eval
  eff_intro q
  eff_apply real_graph
  esa_via fun z => ∃ x, p z.1 x ∧ eval x q = z.2
  · esa_eff
  · simp [h]

theorem of_graph :
    Can (ECODE D X, saQuant X ⟶ₑ ALL f : D → X,
      esa (fun z : D × X => f z.1 = z.2) ⟶ₑ esa f) := by
  eff_intro D _ X _ _ f _
  eff_apply via_graph D X f (fun d x => f d = x) (fun _ _ => Iff.rfl)
  · eff
  · eff

end esa

namespace saQuant
@[effect] theorem unit : Can (saQuant Unit) := by
  eff_unbox
  eff_intro D _ p _
  esa_via fun d => p (d,())
  · esa_eff
  · ext; exact ⟨fun h => ⟨(),h⟩, fun ⟨_,h⟩ => h⟩

@[effect] theorem prop : Can (saQuant Prop) := by
  eff_unbox
  eff_intro D _ p _
  esa_via fun d => p (d,True) ∨ p (d,False)
  · esa_eff
  · ext d
    constructor
    · exact fun h => h.elim (fun h => ⟨_,h⟩) fun h => ⟨_,h⟩
    rintro ⟨x,h⟩
    rcases Classical.prop_complete x with rfl|rfl
    · exact .inl h
    · exact .inr h

@[effect] theorem real : Can (saQuant ℝ) := by
  eff_unbox
  esa_eff

theorem of_surjective :
    Can (ECODE X Y, SAINPUT f : X → Y, ALL _h : Function.Surjective f,
      saQuant X ⟶ₑ saQuant Y) := by
  eff_intro X _ Y _ f _ hf _
  eff_unbox
  eff_intro D _ p _
  esa_via fun d => ∃ x, p (d,f x)
  · esa_eff
  · ext d; exact (hf.exists (p := fun y => p (d,y))).symm

@[effect] theorem prod :
    Can (ECODE X Y, saQuant X ⟶ₑ saQuant Y ⟶ₑ saQuant (X × Y)) := by
  eff_intro X _ Y _ _ _
  eff_unbox
  eff_intro D _ p _
  esa_via fun d => ∃ x y, p (d,x,y)
  · esa_eff
  · simp

@[effect] theorem complex : Can (saQuant ℂ) := by
  eff_apply of_surjective (ℝ × ℝ) ℂ (fun z => Complex.mk z.1 z.2)
    (fun z => ⟨(z.re,z.im),rfl⟩)
  · esa_eff
  · eff

@[effect] theorem subtype :
    Can (ECODE X, saQuant X ⟶ₑ SAINPUT p : X → Prop, saQuant (Subtype p)) := by
  eff_intro X _ _ p _
  eff_unbox
  eff_intro D _ q _
  esa_via fun d => ∃ x, ∃ h : p x, q (d,⟨x,h⟩)
  · esa_eff
  · simp [Subtype.exists]

end saQuant

namespace saEq
@[effect] theorem unit : Can (saEq Unit) := by
  eff_unbox
  esa_via fun _ => True
  · esa_eff
  · simp

@[effect] theorem real : Can (saEq ℝ) := by
  eff_unbox
  esa_eff

@[effect] theorem prop : Can (saEq Prop) := by
  eff_unbox
  esa_via fun z => z.1 ↔ z.2
  · esa_eff
  · simp [eq_iff_iff]

theorem of_injective :
    Can (ECODE X Y, SAINPUT f : X → Y, ALL _h : Function.Injective f,
      saEq Y ⟶ₑ saEq X) := by
  eff_intro X _ Y _ f _ hf _
  eff_unbox
  esa_via fun z => f z.1 = f z.2
  · esa_eff
  · simp [hf.eq_iff]

@[effect] theorem prod :
    Can (ECODE X Y, saEq X ⟶ₑ saEq Y ⟶ₑ saEq (X × Y)) := by
  eff_intro X _ Y _ _ _
  eff_unbox
  esa_via fun z => z.1.1 = z.2.1 ∧ z.1.2 = z.2.2
  · esa_eff
  · simp only [Prod.ext_iff]

@[effect] theorem complex : Can (saEq ℂ) := by
  eff_unbox
  esa_via fun z => z.1.re = z.2.re ∧ z.1.im = z.2.im
  · esa_eff
  · simp only [Complex.ext_iff]

@[effect] theorem subtype :
    Can (ECODE X, saEq X ⟶ₑ ALL p : X → Prop, saEq (Subtype p)) := by
  eff_intro X _ _ p
  eff_apply of_injective _ X Subtype.val Subtype.val_injective
  · esa_eff
  · eff

end saEq

namespace esa
@[effect] theorem ofReal :
    Can (ECODE X, SAINPUT f : X → ℝ, esa (fun x => (f x : ℂ))) := by
  eff_intro X _ f _
  eff_change esa (fun x => Complex.mk (f x) 0)
  esa_eff

/-- Decide a first-order sentence. -/
theorem decide : Can (ALL p : Prop, esaC p ⟶ₑ getE p) := ESABase.decide

@[effect] theorem can_eq_point :
    Can (ECODE X, ALL [SACoord X], saEq X ⟶ₑ decEqE (SAPoint X)) := by
  eff_intro X _ _ _ x y
  eff_via x.val = y.val
  · eff_apply decide
    esa_eff
  · simp only [SAPoint.ext_iff]

@[effect] theorem can_eq_map :
    Can (ECODE X Y, ALL [SACoord X] [SACoord Y],
      saQuant X ⟶ₑ saEq Y ⟶ₑ decEqE (SAMap X Y)) := by
  eff_intro X _ Y _ _ _ _ _ f g
  eff_via ∀ x : X, f x = g x
  · eff_apply decide
    esa_eff
  · simp only [SAMap.ext_iff, funext_iff]

/-- Decide extensional equality on unbundled effective maps. -/
theorem can_eq :
    Can (ECODE X Y, saQuant X ⟶ₑ saEq Y ⟶ₑ
      SAINPUT f g : X → Y, getE (f = g)) := by
  eff_intro X _ Y _ _ _ f _ g _
  eff_via ∀ x : X, f x = g x
  · eff_apply decide
    esa_eff
  · simp only [funext_iff]

end esa

end OAI.NumberTheory.Transcendence.Effective
