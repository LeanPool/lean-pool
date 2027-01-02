/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Refold
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.STA.Fork

/-! # Y-inclusions for refolded pieces -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Square
namespace Piece

variable {z : Station} {t s : Slot} (h : Piece z t s) {p : HPrime} (hp : z.Has p)
include h hp

/-- The morphism `z.Y t p ⟶ₕ z.Y s p` for the canonical branch, descending along the surjective
restriction. -/
def addY : z.Y t p .canon ⟶ₕ z.Y s p .canon :=
  (z.resY s t p .canon).epiDesc _ (z.resY_surj_canon h.live h.le hp)
    (z.ker_resY h.live h.le hp z.valid_canon h.thick).le

lemma sliceY :
    (h.addY hp).comp (z.resY s t p .canon) =
      (z.radY s p .canon).slice t.a t.b := by
  ext; simp [addY]

lemma undoY : (z.resY s t p .canon).comp (h.addY hp) = Hom.id _ := by
  apply cancel_surj (z.resY_surj_canon h.live h.le hp)
  rw [Hom.comp_assoc,h.sliceY,z.resY_slice h.live h.le hp z.valid_canon,Hom.id_comp]

lemma inc_spec :
    (z.home t .canon).Spec (z.home s .canon) p h.inc (h.addY hp) := by
  apply (z.home_spec_res h.live h.le hp z.valid_canon).via_epi
    (z.resY_surj_canon h.live h.le hp)
  rw [h.inc_res,h.sliceY]
  exact (z.home_spec_rad h.live hp z.valid_canon t.b).sub
      (z.home_spec_rad h.live hp z.valid_canon t.a)

end Piece
end OAI.NumberTheory.RankCircuits.Collision
