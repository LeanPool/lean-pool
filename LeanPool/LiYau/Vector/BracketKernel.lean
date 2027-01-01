/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BracketRegular

/-! # The smooth heat kernel for a compact smooth bracket-generating system -/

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

theorem compact_kernel [CompactSpace X]
    (b : ∀ x, BracketRank V x) :
    let A := h.correction V
    letI := h.locallyFinite
    letI := ((h.localFlows V).accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ WeakRegular μ W ∧
      ∃ B : ∀ i, Adjoint μ (W i) (A i),
        ∃ p, (dirichlet μ W (adjointsOf B)).Kernel p ∧ SmoothRows I p := by
  let _ := h.nontrivial_model
  let _ := h.locallyFinite
  let _ := h.full
  let A := h.correction V
  have a := h.correction_spec V
  have f := h.localFlows V
  have e := f.subunit b
  have q := (h.bracket_hypoelliptic b).weak_regular (fun i => (a i).2)
  let _ := (f.accessible b).metric
  let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
  have w : SubunitDistance W := e
  have t : WeakRegular μ W := q
  have B : ∀ i, Adjoint μ (W i) (A i) := fun i => (a i).2
  exact ⟨w,t,B,t.kernel B w⟩

end SmoothDensity
end VectorForm
end
end LiYau
