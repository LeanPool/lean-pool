/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Clamp

/-! # Markov truncation on the complete domain -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X] [IsFiniteMeasureOnCompacts μ]
open UniformSpace

theorem markov (a : A.Space μ) :
    ∃ b : A.Space μ, (∀ᵐ x ∂μ, (A.form μ).j b x = min 1 (max 0 ((A.form μ).j a x))) ∧
      (A.form μ).energy b b ≤ (A.form μ).energy a a := by
  obtain ⟨u, tends⟩ := seq a
  exact (A.form μ).markov_of_core graph_norm tends (fun n => (u n).core_contract)

end DiffusionSymbol
end
end LiYau
