/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Correction.Curve

/-! # Dependent products of ports and labels -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Correction

open Growth NSA Tally HX

open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G}
    {W : Curve C H t} {q : Correction t}
variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

variable [W.HasPi]
  {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
  {A : I → C.Obj} {A' : I → HPrime → H.Obj}
  (α : ∀ i, q.Label W (A i) (A' i)) (hA : Legal A) (hA' : Legal A') (hα : Legal α)

namespace Port

open scoped Classical in
/-- The product of a legal family of ports, taken indexwise. -/
def pi (B : I → q.Port H) (hB : Legal B) : q.Port H where
  atPrime j := Πₕ i, (B i).atPrime j
  legal₀ := by legal
  mod_at j := by
    rw [dim_pi _]
    vfocus_sum
    exact fun i => (B i).mod_at j

open scoped Classical in
@[legal] theorem legal_pi : Legal (@pi G _ H t q) := by
  unfold pi
  legal

end Port

namespace Label

include hA hA' hα

open scoped Classical in
/-- The product of a family of labels, with product bundle, product port and block sensors. -/
def pi : q.Label W (Πₕ i, A i) (fun p => Πₕ i, A' i p) where
  raw := Bundle.pi (fun i => (α i).raw)
  port := Port.pi (fun i => (α i).port) (by legal)
  sensor s j := Hom.block (fun i => (α i).sensor s j)
  sensorsLegal := by legal

open scoped Classical in
omit hA hA' hα in
@[legal] theorem legal_pi : Legal (@pi G _ C _ H t W q _) := by unfold pi; legal

open scoped Classical in
theorem arrow_eval (i : I) :
    (pi α hA hA' hα).Arrow (α i) (Hom.eval A i) (fun _ => Hom.eval _ i) := by
  refine ⟨Bundle.arrow_eval (fun k => (α k).raw) i,
    (fun j => Hom.eval (fun k => (α k).port.atPrime j) i), by legal, fun s j => ?_⟩
  refine Hom.ext fun x => ?_
  exact (Hom.comp_apply ..).trans
    ((Hom.eval_block (g := fun k => (α k).sensor s j)).trans (Hom.comp_apply ..).symm)

open scoped Classical in
theorem arrow_single (i : I) :
    (α i).Arrow (pi α hA hA' hα) (Hom.single A i)
      (fun p => Hom.single (fun k => A' k p) i) := by
  refine ⟨Bundle.arrow_single (fun k => (α k).raw) i,
    (fun j => Hom.single (fun k => (α k).port.atPrime j) i), by legal, fun s j => ?_⟩
  refine Hom.ext fun x => ?_
  exact (Hom.comp_apply ..).trans
    ((Hom.block_single (f := fun k => (α k).sensor s j)).symm.trans (Hom.comp_apply ..).symm)

end Label

open scoped Classical in
instance : (q.curve W).HasPi where
  pi' := Label.pi
  legal_pi' := Label.legal_pi
  arrow_eval' := Label.arrow_eval
  arrow_single' := Label.arrow_single

end OAI.NumberTheory.RankCircuits.SQ.Correction
