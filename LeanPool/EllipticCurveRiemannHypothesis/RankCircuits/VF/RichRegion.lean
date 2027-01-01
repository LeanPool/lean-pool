/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Region
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.RichPool
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Lift
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Expense and charge penalties for rich families -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Region

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

variable {z : Archive} {a : Flank} {I : NSA.Obj.{3}} {r : I → Region z a}
  {U : ∀ i, (z.main.X (r i).slot).Sub}

@[rich] theorem rich_send (hr : Petit r) (hu : Richly U) :
    Richly (fun i => (r i).send (U i)) := by
  cases a
  · exact z.main.rich_poolLow (by rich) (by rich) hu
  · exact z.main.rich_poolHigh (by rich) (by rich) hu

attribute [rich_side] base_pos

@[rich] theorem penalty_expense (hr : Petit r) (hu : Richly U) :
    Penalty (fun i => (r i).expense (U i)) := by unfold expense; rich

@[rich] theorem penalty_charge {X : ∀ i, (z.main.X (r i).slot).Flag}
    (hr : Petit r) (hx : Richly X) :
    Penalty (fun i => (r i).charge (X i)) := by
  simp -index only [charge_eq]
  rich

end OAI.NumberTheory.RankCircuits.VF.Region
