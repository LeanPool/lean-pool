/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pool.Flags
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Paint
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Meet

/-! # Richness under low and high pooling -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA Growth HX HX.Obj

variable (z : Station) {I : NSA.Obj.{3}} {L H : I → Slot}

@[rich] theorem rich_poolLow {U : ∀ i, (z.X (L i)).Sub}
    (l : Petit L) (h : Petit H) (u : Richly U) :
    Richly (fun i => z.poolLow (L i) (H i) (U i)) := by
  simp -index only [poolLow_eq]
  rich

@[rich] theorem rich_poolHigh {U : ∀ i, (z.X (H i)).Sub}
    (l : Petit L) (h : Petit H) (u : Richly U) :
    Richly (fun i => z.poolHigh (L i) (H i) (U i)) := by
  simp -index only [poolHigh_eq]
  rich

end OAI.NumberTheory.RankCircuits.Square.Station
