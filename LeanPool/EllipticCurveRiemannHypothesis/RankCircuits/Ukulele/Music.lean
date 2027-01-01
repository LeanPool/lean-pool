/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ukulele.Tuning

/-! # The soundboard map and its ring properties -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Uke Igneous NSA Growth HX ScaleSeq
variable (z : Archive)

variable {A B : ActiveMat z.E}

open scoped Classical in
/-- Total action by fractions on Tuned. -/
def soundboard (A : ActiveMat z.E) : (z.main.X hiSlot).End :=
  if h : z.Tuned A then
    ((z.chords.root (z.tuning A)).inv (z.tuning_bijective h)).comp
      (z.chords.play (z.tuning A • A))
  else 0

open scoped Classical in
@[legal] theorem legal_soundboard : Legal z.soundboard := by
  unfold soundboard
  legal

open scoped Classical in
theorem soundboard_strike (h : z.Tuned A) : z.chords.Strike A (z.soundboard A) := by
  have c := z.tuning_clears A
  rw [soundboard,dite_eq_left h]
  refine ⟨_,c.whole,c.integral,Hom.isUnit_iff.mpr (z.tuning_bijective h),?_⟩
  ext; simp

open scoped Classical in
theorem soundboard_zero : z.soundboard 0 = 0 := by
  have e : NF.price (0 : ActiveMat z.E) = 0 := by
    have i : HFinite (Active z.E) := inferInstance
    standardize with i; exact rowPrice_zero
  rw [(z.soundboard_strike (z.tuned (A := 0) (by trop))).eq_play
    (by standardize; exact integral_zero),z.chords_zero]

open scoped Classical in
theorem soundboard_one : z.soundboard 1 = 1 :=
  ((z.soundboard_strike (z.tuned (NF.audition_one z.k).mod)).eq_play
    (by standardize; exact @Square.integral_one _ _ (_) (_))).trans z.chords_one

open scoped Classical in
theorem soundboard_add (a : heightS.Mod (NF.price A)) (b : heightS.Mod (NF.price B)) :
    z.soundboard (A+B) = z.soundboard A + z.soundboard B :=
  (z.soundboard_strike (z.tuned_add a b)).unique
    ((z.soundboard_strike (z.tuned a)).add (z.soundboard_strike (z.tuned b)))

open scoped Classical in
theorem soundboard_mul (a : heightS.Mod (NF.price A)) (b : heightS.Mod (NF.price B)) :
    z.soundboard (A*B) = z.soundboard A * z.soundboard B :=
  (z.soundboard_strike (z.tuned_mul a b)).unique
    ((z.soundboard_strike (z.tuned a)).mul (z.soundboard_strike (z.tuned b)))

open scoped Classical in
theorem soundboard_full (h : z.Tuned A) (f : NF.Full A) : (z.soundboard A).Bijective := by
  rw [soundboard,dite_eq_left h]
  exact (Hom.inv_bijective _).comp (z.tuning_full h f)

open scoped Classical in
/-- Totalized as automorphisms for full Tuned. -/
def instrument (A : ActiveMat z.E) : (z.main.X hiSlot).Aut :=
  if h : z.Tuned A ∧ NF.Full A then ⟨_,z.soundboard_full h.1 h.2⟩ else 1

open scoped Classical in
@[legal] theorem legal_instrument : Legal z.instrument := by
  have f : Legal (fun A : ActiveMat z.E => NF.Full A) := by
    apply IsPredicate.legal
    unfold IsPredicate
    standardize; exact ⟨_,fun _ => Iff.rfl⟩
  unfold instrument
  legal

open scoped Classical in
theorem instrument_hom (h : NF.Audition A) : (z.instrument A).hom = z.soundboard A := by
  rw [instrument,dite_eq_left ⟨z.tuned h.mod,h.full⟩]

end OAI.NumberTheory.RankCircuits.Archive
