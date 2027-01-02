/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Reef.Produce
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.DAG.Gossip
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.DAG.Writes
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Transport.Cargo

/-! # Fields of equipped structures -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open HX HX.Obj
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- First part of XTR: from bridge and failed expansion, get three
ingredients for the second part: located cubes, iteration, and a channel
back across the bridge. -/
theorem Equipped.fields {H : Scale} {κ₂ : HX.Sig H} {E : HX H κ₂}
    {P : Recipient E} (h : Equipped V P) (n : NoPort V) :
    Fields V P :=
  ⟨h.coarse,h.fine.le,Reef.produces h.coarse (h.gossip (Stack.refl V)) n,h.writes,h.carries⟩

end OAI.NumberTheory.RankCircuits.XTR
