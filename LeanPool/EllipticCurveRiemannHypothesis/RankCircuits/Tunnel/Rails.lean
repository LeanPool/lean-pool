/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Tariff
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Reel.Into
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Express tubes and ferrying from low slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth Igneous Square HX VF Tunnel ScaleSeq
variable (z : Archive) {s : Slot}

attribute [local instance] Rails.wealth

/-- Plain high-pool tickets upstairs. -/
def roofTube (l : Low s) : Arena.Tube z.High (z.Pool s) :=
  (z.hReg l).bar.tube (Rails.good _) (Rails.ready _ (by legal))

/-- Local low-pool tickets downstairs. -/
def localTube (l : Low s) : Arena.Tube (z.stageView s) (z.Pool s) :=
  (z.lReg l).bar.tube (Rails.good _) (Rails.ready _ (by legal))

/-- The tube from the high view to the pool of a low slot, given by `roofTube`. -/
def express (l : Low s) : Arena.Tube z.High (z.Pool s) :=
  z.roofTube l

@[legal] theorem legal_roofTube : Legal (@roofTube z) := by
  legal_intro I s hs l hl
  unfold roofTube
  exact Bar.plot_tube (Rails.ready _ (by legal))

@[legal] theorem legal_localTube : Legal (@localTube z) := by
  legal_intro I s hs l hl
  unfold localTube
  exact Bar.plot_tube (Rails.ready _ (by legal))

@[legal] theorem legal_express : Legal (@express z) := by unfold express; legal

/-- The image in the pool of `x`, pushed into the high view and shipped along the express tube. -/
def ferry (l : Low s) (x : z.Zg.Pt) : (z.Pool s).Pt :=
  (z.express l).ship (z.into x)

@[legal] theorem legal_ferry : Legal (fun s (l : Low s) => z.ferry l) := by unfold ferry; legal

/-- Visible to both sides (and audience protected). -/
def Visible (l : Low s) (x : z.Zg.Pt) : Prop :=
  (z.express l).Link (z.into x) (z.ferry l x) ∧ ∃ y, (z.localTube l).Link y (z.ferry l x)

theorem visible_iff (l : Low s) (x) :
    z.Visible l x ↔ (z.express l).envelope.D (z.into x) = 0 ∧
      (z.localTube l).symm.envelope.D (z.ferry l x) = 0 := by
  rw [Visible,Arena.Tube.link_iff,and_iff_left
      (show (z.express l).ship (z.into x) = z.ferry l x from rfl)]
  change _ ∧ (∃ y, (z.localTube l).symm.Link (z.ferry l x) y) ↔ _
  simp_rw [Arena.Tube.link_iff]; simp

end OAI.NumberTheory.RankCircuits.Archive
