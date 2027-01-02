/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.STA.Paint

/-! # Richness of painting for a station -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA

@[rich] theorem rich_paint (z : Station) {I : NSA.Obj.{3}} {s : I → Slot}
    {p : I → HPrime} {m : I → Mode} {U : ∀ i, (z.X (s i)).Sub}
    (hs : Petit s) (hp : Petit p) (hm : Petit m) (hu : Richly U) :
    Richly (fun i => z.paint (s i) (p i) (m i) (U i)) := by unfold paint; rich

end OAI.NumberTheory.RankCircuits.Square.Station
