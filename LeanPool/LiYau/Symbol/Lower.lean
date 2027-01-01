/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GraphClosure
public import LeanPool.LiYau.Symbol.Space

/-! # Lower semicontinuity of the completed symbol form -/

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

theorem lower {u : ℕ → A.Space μ} {v : Lp ℝ 2 μ} {C : ℕ → ℝ} {M : ℝ}
    (t : Tendsto (fun n => (A.form μ).j (u n)) atTop (𝓝 v))
    (b : ∀ n, (A.form μ).energy (u n) (u n) ≤ C n) (l : Tendsto C atTop (𝓝 M)) :
    ∃ a : A.Space μ, (A.form μ).j a = v ∧ (A.form μ).energy a a ≤ M :=
  (A.form μ).lower_of_graph_norm graph_norm t b l

end DiffusionSymbol
end
end LiYau
