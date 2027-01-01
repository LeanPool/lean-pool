/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.CompactBracket
public import LeanPool.LiYau.Vector.DGOrders

/-! # Local Li–Yau on a manifold from the two individual Euclidean DG estimates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
variable [ν.IsAddHaarMeasure] [LocallyCompactSpace X] [SecondCountableTopology X]

variable [I.Boundaryless] [PreconnectedSpace X]

namespace SmoothDensity
variable [Nontrivial X] (h : SmoothDensity I μ ν)


theorem local_bracket (b : ∀ x, BracketRank V x)
    (g : DG08 (E × (ℝ × ℝ)) (chartFamily E ι)) :
    let A := h.correction V
    letI := ((h.localFlows V).accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ LocalEstimate W A ∧
      ∀ K : Set X, IsCompact K →
        ∃ r C, 0 < r ∧ 1 ≤ C ∧ Backward W A K r dgScale C ∧
          ∀ x ∈ K, ∀ R ≤ r, IsCompact (closedBall x R) := by
  let A := h.correction V
  have a := (h.localFlows V).accessible b
  have d := h.control b
  let _ := h.locallyFinite
  let _ := h.full
  let _ := h.nontrivial_model
  have l := a.interior (h.dg (h.correction_spec V) a b g.input)
  let _ := a.metric
  let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
  have z : LocalInterior W A := l
  exact ⟨d,z.local_ly,fun _ k => z.dg_local k⟩

end SmoothDensity
end VectorForm
end
end LiYau
