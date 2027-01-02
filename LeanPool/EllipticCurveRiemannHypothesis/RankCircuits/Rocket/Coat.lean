/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rocket.Chord
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rocket.Bare

/-! # Relays for actor matrices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Harp Dynamo
variable (z : Archive) [z.Ukulele]

variable {A : ActorMat z.E}

lemma relays_actor (h : Varnish z.E A) {c : topS.R} {d : gS.R} (t : Tracks c d) :
    z.Relays (Loss.owe (z.driveActor A) c) (Loss.owe (z.stageOp hiSlot A) d) := by
  have e : z.atop (awaken z.E A) = z.stageOp hiSlot A := by ext x; exact z.atop_actor h x
  rw [← e]
  exact z.relays_atop (z.actor_inBudget h) ((awaken_clone _).full h.2.1) t

end OAI.NumberTheory.RankCircuits.Archive
