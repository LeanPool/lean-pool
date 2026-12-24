/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GraphClosure
public import LeanPool.LiYau.Lie.Core

/-! # Lower semicontinuity before imposing the Markov property -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
omit [LieGroup I ∞ X] [BorelSpace X]

theorem lower {u : ℕ → Space μ V} {v : Lp ℝ 2 μ} {C : ℕ → ℝ} {M : ℝ}
    (t : Tendsto (fun n => (form μ V).j (u n)) atTop (𝓝 v))
    (b : ∀ n, (form μ V).energy (u n) (u n) ≤ C n) (l : Tendsto C atTop (𝓝 M)) :
    ∃ a : Space μ V, (form μ V).j a = v ∧ (form μ V).energy a a ≤ M :=
  (form μ V).lower_of_graph_norm graph_norm t b l

end Horizontal
end
end LiYau
