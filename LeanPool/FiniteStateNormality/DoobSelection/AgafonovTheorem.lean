/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.DoobSelection.Theorem
public import LeanPool.FiniteStateNormality.DoobSelection.CoreCompatibility

/-! The measure theorem instantiated for the unchanged production selector. -/

@[expose] public section


namespace Agafonov.Selector
open MeasureTheory
variable {α : Type*} {Q : Type*} [Finite α]
variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem doob_partial_measure_le (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) {s : Set (ℕ → α)} (hs : NullMeasurableSet s (DoobSelection.bernoulli μ)) :
    DoobSelection.bernoulli μ (DoobSelection.selectedPreimage M.toDoobSelection s) ≤
      DoobSelection.bernoulli μ s :=
  DoobSelection.measure_selectedPreimage_le_null μ M.toDoobSelection hs

theorem doob_measure_preservation (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (h : ∀ᵐ x ∂DoobSelection.bernoulli μ, M.InfiniteOutput x)
    {s : Set (ℕ → α)} (hs : NullMeasurableSet s (DoobSelection.bernoulli μ)) :
    DoobSelection.bernoulli μ (DoobSelection.selectedPreimage M.toDoobSelection s) =
      DoobSelection.bernoulli μ s := by
  classical
  apply DoobSelection.measure_selectedPreimage_eq_of_ae_infinite_null μ M.toDoobSelection _ hs
  filter_upwards [h] with x hx
  exact (M.toDoobSelection_infiniteOutput_iff x).mpr hx

end Agafonov.Selector
