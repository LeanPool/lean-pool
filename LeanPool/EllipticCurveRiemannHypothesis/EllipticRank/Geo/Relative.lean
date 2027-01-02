/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Goal
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Realize
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Assemble

/-! # The goal relative to sampling -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing

variable {G : Scale} {kx : Sig G} {C : HX G kx}

open ScaleSeq

open scoped Classical in
open scoped SAM.Clock Stage in
/-- The `Track` structure on stage `p` at scale `G` obtained from a live stage, using the clock
dial. -/
abbrev Live.track {p : ★(Stage)} (l : Live p) (h : EjS 2 ≤ G) : Track p G where
  dial := clock h
  rate := by
    have e : Nbar p = ((★(p.n) : ℕˢ) : ℝˢ) := by standardize; rfl
    rw [e,l.size,N0,hnatCast_pow,q_clock]
  turn := l.turn
  tolerance := by
    have e : (clock h).N = ★(2*p.half) := l.turn.symm
    apply le_trans _ (show ((clock h).N : ℝˢ)⁻¹ ≤ _ from by trop only)
    rw [e]
    standardize; rises

open scoped Classical in
/-- Input claim (supplied by `SAM.sampling`). -/
def NeedsSampling : Prop :=
  ∀ {G : Scale} {kx : Sig G} {C : HX G kx} (c : SAM.Clock G) (V : C.Obj),
    SAM.Sampling c V

open scoped Classical in
private theorem finish (sam : NeedsSampling) (p : ★(Stage)) (l : Live p) :
    Can ★(p.L) (model p) := by
  refine ⟨host p, by standardize; exact p.fits, ?_⟩
  intro G kx C h V d odd u active
  let a : Console p V := {
    hostAction := u
    live := fun g ready => active _ (by standardize with ready; exact ready)
    length := d
    odd := odd }
  let := l.track h
  have : (meter p G).Fast := inferInstanceAs ((clock h).Fast)
  exact a.block (sam _ _)

open scoped Classical in
/-- A stock with veto (per `Goal`), given Sampling. -/
theorem relative (sam : NeedsSampling) : Goal := by
  intro L h
  obtain ⟨p,l,eL,ee⟩ := realize h
  rw [← ee,← eL]
  exact finish sam p l

end OAI.NumberTheory.EllipticRank.Geo
