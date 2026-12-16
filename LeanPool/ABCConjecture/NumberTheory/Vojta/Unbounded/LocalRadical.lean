/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Geometry.ArithmeticJacobian.HeightCriterion

/-! Local radical term, in Place/step conventions. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Arith Classical in
/-- The contribution of a place to the radical of the coordinate ratios. -/
def OAI.NumberTheory.Vojta.Unbounded.localRad {ι E : Type} [Field E] [NumberField E]
    (a : ι → E) (v : Place E) : ℝ :=
  if ∀ i j, v.abv (a i) = v.abv (a j) then 0
  else OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v
