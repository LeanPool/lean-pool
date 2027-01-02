/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Pocket
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FW.Stencil

/-! # Assembly from a sampling -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

variable [track : Track p G]
open scoped Track SAM.Clock

open scoped Classical in
/-- Common recipe meeting head-loss targets gives FW cube. -/
def buildCube {r} (h : a.Running r) : FW.Cube p V where
  toSkeleton := a.avatar r
  mod_n := show G.Mod (Nbar p) by trop only [Track.link p G]
  big := show 1 ≺ Nbar p by trop only [Track.link p G]
  sep := a.odd
  signal_pos := show 0 < G.res (mist p) by rtrop only [Track.link p G]
  legal_store := a.legal_store
  legal_edge := a.legal_march r
  fixed := a.march_fixed r
  sends := a.march_sends r
  square := a.march_square r
  short := a.short h
  rough := a.rough
  clear := a.clear
  mist := a.foggy
  pack s hr hb _ := ⟨a.supply h s hr hb⟩

open scoped Classical in
include a in
/-- Thus a console rules out expansion: it would let Sampling supply
the recipe, contradicting FW obstruction. -/
theorem block [(meter p G).Fast] (sam : SAM.Sampling (meter p G) V) :
    ¬ SAM.Port (meter p G) V := by
  intro h
  obtain ⟨r,g⟩ := a.synthesize sam h
  exact (a.buildCube g).absurd

end Console
end OAI.NumberTheory.EllipticRank.Geo
