/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Curves.PeriodDefs
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Drive.Defs
public import LeanPool.OddZetaValues.Groups.MatrixField

/-!
# Quantitative input on curve periods

Capture any finite list in the field of a single drive comparison matrix
with polynomial gate thresholds.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

/--
The condition `∀ (α : Type) [Finite α] (x : α → ℂ), (∀ i, x i ∈ Curves.periodField) → ∃ (K :
IntermediateField ℚ ℂ) (_ …` in the `MixedTate` construction.
-/
def CurveDriveSpec : Prop :=
  ∀ (α : Type) [Finite α] (x : α → ℂ), (∀ i, x i ∈ Curves.periodField) →
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
    (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι) (V : Drive.Vertex K ι),
    V.Ready True ∧ Continuous V.gal ∧ ∀ i, x i ∈ Groups.matrixField qbar V.P

end OAI.NumberTheory.Transcendence.MixedTate
