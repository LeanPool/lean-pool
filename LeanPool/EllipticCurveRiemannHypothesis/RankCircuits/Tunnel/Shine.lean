/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: visible kiln.
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Glance
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Hearthway
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Visibility at low slots is a kiln -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth

namespace Archive
open Igneous Square Leaf Tunnel Arena
variable (z : Archive) {s : Slot}

theorem visible_kiln (l : Low s) : Kiln (z.Visible l) := by
  have K : Kiln (fun y => ∃ u, (z.localTube l).Link u y) := by
    simp_rw [show (fun y => ∃ u, (z.localTube l).Link u y) = _ from
      (funext fun y => propext ((z.localTube l).symm.open_end y).symm)]
    exact (z.localTube l).symm.open_kiln
  exact (z.express l).transport_kiln K

end Archive
end OAI.NumberTheory.RankCircuits
