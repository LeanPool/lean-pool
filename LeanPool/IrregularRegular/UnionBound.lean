/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Supply
import Mathlib.Tactic

/-! Combining the bad-event estimates by a union bound. -/

public section

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace IrregularRegular

/-- A discrepancy event and all of the type-supply events can be avoided at
once if the sum of their probability bounds is less than one. -/
theorem exists_avoiding_bad_events {Ω τ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Finset τ)
    (D : Set Ω) (F : τ → Set Ω) (p : ℝ≥0∞) (u : τ → ℝ≥0∞)
    (hD : μ D ≤ p) (hF : ∀ i ∈ T, μ (F i) ≤ u i)
    (hsum : p + ∑ i ∈ T, u i < 1) :
    ∃ ω : Ω, ω ∉ D ∧ ∀ i ∈ T, ω ∉ F i := by
  classical
  by_contra H
  push Not at H
  have hcover : D ∪ ⋃ i ∈ T, F i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    by_cases hw : ω ∈ D
    · exact Or.inl hw
    · obtain ⟨i, hi, h⟩ := H ω hw
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, h⟩)
  have hU : μ (⋃ i ∈ T, F i) ≤ ∑ i ∈ T, μ (F i) := measure_biUnion_finset_le _ _
  have hlt : μ (D ∪ ⋃ i ∈ T, F i) < 1 :=
    (measure_union_le _ _).trans_lt ((add_le_add hD (hU.trans (sum_le_sum hF))).trans_lt hsum)
  simp only [hcover, measure_univ, lt_self_iff_false] at hlt

end IrregularRegular
