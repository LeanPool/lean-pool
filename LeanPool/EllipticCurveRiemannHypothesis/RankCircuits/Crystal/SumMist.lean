/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.Mist.Rules

/-! # Sum estimates -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal

/- Additional triggers for sums in ℕ and ℤ, for degree inequality automation. -/
namespace SumMist

@[scoped mist_rule] lemma plus (x y : ℕ) :
    ((x+y:ℕ):ℝ) ≤ 2 * max (x:ℝ) (y:ℝ) ∧
    (x:ℝ) ≤ ((x+y:ℕ):ℝ) ∧
    (y:ℝ) ≤ ((x+y:ℕ):ℝ) := by mist only

@[scoped mist_rule] lemma add (x y : ℤ) :
    ((x+y:ℤ):ℝ) ≤ 2 * max (x:ℝ) (y:ℝ) ∧
    2 * min (x:ℝ) (y:ℝ) ≤ ((x+y:ℤ):ℝ) := by mist only

@[scoped mist_rule] lemma sub (x y : ℤ) :
    ((x-y:ℤ):ℝ) = ((x + -y : ℤ):ℝ) := by rw [sub_eq_add_neg]

end SumMist
end OAI.NumberTheory.RankCircuits.Crystal
