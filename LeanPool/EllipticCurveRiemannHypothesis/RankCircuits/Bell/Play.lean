/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: use Ukulele
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Marker.Orbit
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.DrivePerm

/-! # The motion action as a synchronous play -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Archive
open NSA Igneous Square
variable (z : Archive) [z.Ukulele]

/-- The action of motions on `z.Z` packaged as a monoid-homomorphic play. -/
abbrev motionPlay : Sync.Play z.Z where
  toFun := z.motion
  map_one' := z.motion_one
  map_mul' := z.motion_mul

theorem motionPlay_apply (s) : z.motionPlay s = z.motion s := rfl

end Archive
end OAI.NumberTheory.RankCircuits
