/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Championship
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Airport
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Echo.Audible
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Por.Motion
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Long
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Pulse
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Endgame.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Honor

/-! # Air budget for cabs -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable {z : Archive}

open SQ Eng Collision Filter

/-- Choose the reference games and tracks simultaneously; deduce the layout bounds. -/
theorem Cab.airBudget (F : Cab z) (r : F.Lit) (c : F.Choreography)
    (b : Ballet.Theorem) :
    AirBudget z := by
  intro G
  obtain ⟨ξ,w,por⟩ := (Strip.strut_slow.and (Por.motion (sharp_air z) r F.pulse)).exists
  obtain ⟨ε,v,⟨_,⟨t⟩⟩,fr,h,hv,flight,k,_,games⟩ := (Strip.strut_slow.and
    (por.and ((r.freight G).and ((r.hoard G 0).and ((r.hoard G G.v).and
      (r.flight.and (r.stadium G b c))))))).exists
  let M : Compass F ξ ε := ⟨by trop only [w], by trop only [v], sharp_air z, t⟩
  have u : Por.Span F ξ ε := ⟨by trop only [w], by trop only [v]⟩
  obtain ⟨K,l⟩ := Clutch.launch v.1 fr h (flight.tow v hv h) games
  exact ⟨M.tracks,1024*K,by linarith only [l.big], l.budget M _ u (Or.inl rfl),
    l.budget M _ u (Or.inr rfl)⟩

end OAI.NumberTheory.RankCircuits.Assembly
