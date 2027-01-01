/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Analytic
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSum

/-! # Pockets of scales -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Scale
open Growth

/-- Scale with room in the test horizon for exponentiating moderate sizes. -/
class Pocket (G : Scale) : Prop where
  gap' : 1 ≺ₐ[G.v] hlog horizonH

end OAI.NumberTheory.RankCircuits.NSA.Scale
