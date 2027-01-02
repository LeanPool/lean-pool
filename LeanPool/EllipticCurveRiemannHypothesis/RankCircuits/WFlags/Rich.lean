/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Basic
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Lift

/-! # Degree reward for petit data -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle

open NSA Growth Tally HX HX.Obj

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {W : Curve C H t} [C.Compact]
variable {I : NSA.Obj.{3}} {A : I → C.Obj} {B : I → HPrime → H.Obj}
  {x : ∀ i, W.Bundle (A i) (B i)} {F : ∀ i, (A i).Flag} {k : I → t.Speed}

@[rich] theorem reward_dg (h : Petit A) (b : Petit B) (l : Petit x)
    (f : Richly F) (s : Petit k) :
    Reward (fun i => (x i).dg (F i) (k i)) := by unfold dg; rich

end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
