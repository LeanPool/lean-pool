/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartInterior
public import LeanPool.LiYau.Vector.BracketCompact

/-! # The compact theorem with the Euclidean DG input -/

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

theorem LocalFlows.compact_dg [Nontrivial E] [CompactSpace X] [Nontrivial X] (f : LocalFlows V)
    (b : ∀ x, BracketRank V x)
    (h : SmoothDensity I μ ν)
    (g : DGInput (E × (ℝ × ℝ)) (chartFamily E ι)) :
    let A := h.correction V
    letI := h.locallyFinite
    letI := (f.accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ LocalInterior W A ∧ (Hypoelliptic μ W A →
      ∃ B : ∀ i, Adjoint μ (W i) (A i),
        ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ Estimates B p δ M ∧
          ∃ r : ℝ, IsLeast (form μ W).positiveSpectrum r ∧
            IsGreatest ((dirichlet μ W (adjointsOf B)).formRates (dominant (adjointsOf B)) p) r ∧
            IsGreatest (smoothRates W μ p) r) := by
  let A := h.correction V
  let _ := h.locallyFinite
  let _ := h.full
  have B : ∀ i, Adjoint μ (V i) (A i) := fun i => (h.correction_spec V i).2
  have e := f.subunit b
  have a := f.accessible b
  have l := a.interior (h.dg (h.correction_spec V) a b g)
  let _ := a.metric
  let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
  have w : SubunitDistance W := e
  have B' : ∀ i, Adjoint μ (W i) (A i) := B
  exact ⟨w,l,fun q => ⟨B',(q.weak_regular B').compact B' w l⟩⟩

end VectorForm
end
end LiYau
