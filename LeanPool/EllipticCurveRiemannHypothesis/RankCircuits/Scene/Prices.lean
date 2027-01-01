/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Scene
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MNP

/-! # Prices in scenes -/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Scene

/-- Every finite site set admits modular distances realizing
all nominal within-apartment distances. -/
def ModularPrices (S : Scene) : Prop :=
  ∀ s : Finset S.Site, ∃ d, Modular.Distances s d ∧
    ∀ (x y : s) (r : ℝ), Step x.val y.val r → d x y = r

end OAI.NumberTheory.RankCircuits.Scene
