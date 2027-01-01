/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Iso
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.PiMap

/-! # Fleets of flags over a family -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Iso
open NSA

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {I : NSA.Obj.{0}} [G.Small I]
variable {A : I → C.Obj}

/-- Block aut. -/
def fleet (f : ∀ i, (A i).Aut) (la : Legal A := by legal) (lf : Legal f := by legal) :
    (Πₕ i, A i).Aut where
  hom := Hom.block fun i => (f i).hom
  bijective := by
    apply Hom.Surjective.bijective _ le_rfl
    rw [← Hom.range_eq_top_iff, Hom.range_block]
    simp (disch := licit)

@[legal] theorem legal_fleet : Legal (@fleet G _ C) := by unfold fleet; legal

variable {f f₁ f₂ : ∀ i, (A i).Aut} {la : Legal A}
variable {lf : Legal f} {l₁ : Legal f₁} {l₂ : Legal f₂}

lemma eval_fleet {s : Obs G} (x : (Πₕ i, A i).El s) (i) :
    (fleet f la lf x).eval i = f i (x.eval i) := Hom.eval_block

lemma fleet_one (h : ∀ i, f i = 1) :
    fleet f la lf = 1 := by
  ext; simp [eval_fleet,h]

lemma fleet_mul (h : ∀ i, f i = f₁ i * f₂ i) :
    fleet f la lf = fleet f₁ la l₁ * fleet f₂ la l₂ := by
  ext; simp [eval_fleet,h]

lemma fleet_image_pi (U : ∀ i, (A i).Sub) (lU : Legal U := by legal) :
    (fleet f la lf).image (Obj.Sub.pi U) = Obj.Sub.pi (fun i => (f i).image (U i)) :=
  Hom.image_block_pi
end OAI.NumberTheory.RankCircuits.HX.Iso
