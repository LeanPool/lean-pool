/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Tactic.Sums
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Tactic.Split
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Tactic.Convex
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Optimization

/-! # Entry point of the rich tactic -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

attribute [rich_reduce] RewardOn PenaltyOn

end OAI.NumberTheory.RankCircuits.NSA
