/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Plates
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.SumHom

/-! # Legality of column emission, masking and billing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Plates
open NSA HX

variable {plain : Bool} (z : Plates plain)
  {I : NSA.Obj.{0}} [z.G.Small I]

/-- The residual mapping the section inputs to a slot. -/
def emitCols (s : Slot) (x y : ℝˢ) (c : I → z.branch) :
    ((Πₕ _ : I, z.V x) ×ₕ z.V y) ⟶ₕ z.X s :=
  (-(Hom.copi (fun i => (z.br s (c i)).comp (z.ev s x)))).copair (z.ev s y)

/-- Mask over a target slot cut. -/
def maskCols (s : Slot) (x y : ℝˢ) (c : I → z.branch)
    (U : (z.X s).Sub) : ((Πₕ _ : I, z.V x) ×ₕ z.V y).Sub :=
  (z.emitCols s x y c).preimage U

/-- Height of mask. -/
def bill (s : Slot) (x y : ℝˢ) (c : I → z.branch) (U : (z.X s).Sub) : z.G.R :=
  z.height (z.maskCols s x y c U).zone

@[legal] theorem legal_emitCols : Legal (@emitCols _ z) := by unfold emitCols; legal

@[legal] theorem legal_maskCols : Legal (@maskCols _ z) := by unfold maskCols; legal

@[legal] theorem legal_bill : Legal (@bill _ z) := by unfold bill; legal

end OAI.NumberTheory.RankCircuits.Square.Plates
