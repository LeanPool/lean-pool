/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Whisk.Formula

/-! # Test-valued propositions and their formulas -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter Growth

open scoped Whisk

example {G : Scale} (hG : ⊥ < G)
    (I : Obj.{1}) [Testable I] (a : I → ℝˢ) (b : I → G.R) (la : Legal a) (lb : Legal b)
    (h : ∀ i, 1 ≼ a i → (b i).val ≤ₐ[2] 0) :
    ∀ᶠ q in Swell, ∀ i, 1 ≼ₐ[q] a i → (b i).val ≤ₐ[q] 0 := by
  whisk
  exact h

end OAI.NumberTheory.RankCircuits.NSA
