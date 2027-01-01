/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Legal

/-!
# A spelling of `legal` suitable for a simp discharger
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open NSA

/-- Variant of `legal` for use as a simp discharger. Also tries to unfold
`autoParam`, and records the stated goal as the type of the proof, which `simp` compares with
reducible transparency. Example: `simp (disch := licit)`. -/
scoped macro &"licit" : tactic =>
  `(tactic| ((try unfold autoParam); refine id ?_; with_unfolding_all legal))

end OAI.NumberTheory.RankCircuits.NSA
