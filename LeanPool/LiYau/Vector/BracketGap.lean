/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.EigenBound

/-! # The first positive smooth eigenvalue for a compact smooth bracket-generating system -/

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

theorem compact_gap [CompactSpace X]
    (b : ∀ x, BracketRank V x) :
    let A := h.correction V
    letI := h.locallyFinite
    letI := ((h.localFlows V).accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    ∃ B : ∀ i, Adjoint μ (W i) (A i),
      ∃ p, (dirichlet μ W (adjointsOf B)).Kernel p ∧ SmoothRows I p ∧
        (form μ W).positiveSpectrum = smoothSpectrum W A ∧
        smoothRates W μ p = (dirichlet μ W (adjointsOf B)).formRates (dominant (adjointsOf B)) p ∧
        ∃ r, IsLeast (smoothSpectrum W A) r ∧ r ∈ upperBounds (smoothRates W μ p) := by
  let _ := h.locallyFinite
  let _ := h.full
  obtain ⟨w,q,B,p,K,c⟩ := h.compact_kernel b
  let _ := ((h.localFlows V).accessible b).metric
  obtain ⟨s,t,r,i,u,_⟩ := q.gap B K w
  exact ⟨B,p,K,c,s,t,r,i,u⟩

end SmoothDensity
end VectorForm
end
end LiYau
