/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartRegularity
public import LeanPool.LiYau.Vector.LocalBracket

/-! # The compact theorem from two Euclidean PDE inputs -/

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

theorem compact_euclidean [CompactSpace X]
    (b : ∀ x, BracketRank V x)
    (q : HormanderInput ν ι)
    (g : DG08 (E × (ℝ × ℝ)) (chartFamily E ι)) :
    let A := h.correction V
    letI := h.locallyFinite
    letI := ((h.localFlows V).accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ LocalInterior W A ∧
      ∃ B : ∀ i, Adjoint μ (W i) (A i),
        ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ Estimates B p δ M ∧
          ∃ r : ℝ, IsLeast (form μ W).positiveSpectrum r ∧
            IsGreatest ((dirichlet μ W (adjointsOf B)).formRates (dominant (adjointsOf B)) p) r ∧
            IsGreatest (smoothRates W μ p) r := by
  let _ := h.nontrivial_model
  let _ := h.locallyFinite
  let _ := h.full
  have r := h.hypoelliptic (h.correction_spec V) b q
  have c := h.compact_bracket b g.input
  exact ⟨c.1,c.2.1,c.2.2 r⟩

end SmoothDensity
end VectorForm
end
end LiYau
