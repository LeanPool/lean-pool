/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartFlow
public import LeanPool.LiYau.Vector.CompactDG

/-! # The compact bracket-generating theorem without prescribed flows or control metric -/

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

include h
omit [BorelSpace X] [BorelSpace E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [ν.IsAddHaarMeasure] [FiniteDimensional ℝ E] [IsManifold I ∞ X] [I.Boundaryless] in
theorem nontrivial_model : Nontrivial E := by
  obtain ⟨x,y,b⟩ := exists_pair_ne X
  obtain ⟨e,_,_,i⟩ := h x
  by_contra! p
  have d : e.source = {x} := by
    ext z
    exact ⟨fun j => e.injOn j i (Subsingleton.elim _ _),fun j => (mem_singleton_iff.mp j).symm ▸ i⟩
  have c : IsClopen e.source := ⟨by rw [d]; exact isClosed_singleton,e.open_source⟩
  have j : y ∈ e.source := by rw [c.eq_univ ⟨_,i⟩]; trivial
  exact b (e.injOn i j (Subsingleton.elim _ _))

omit [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [I.Boundaryless]
  [Fintype ι] in
theorem localFlows [Finite ι] (V : ι → Field I X) : LocalFlows V := by
  let _ := Fintype.ofFinite ι
  let _ := h.nontrivial_model
  exact h.flows V

omit [BorelSpace X] in
theorem control (b : ∀ x, BracketRank V x) :
    letI := ((h.localFlows V).accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W := (h.localFlows V).subunit b

theorem compact_bracket [CompactSpace X]
    (b : ∀ x, BracketRank V x)
    (g : DGInput (E × (ℝ × ℝ)) (chartFamily E ι)) :
    let A := h.correction V
    letI := h.locallyFinite
    letI := ((h.localFlows V).accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ LocalInterior W A ∧ (Hypoelliptic μ W A →
      ∃ B : ∀ i, Adjoint μ (W i) (A i),
        ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ Estimates B p δ M ∧
          ∃ r : ℝ, IsLeast (form μ W).positiveSpectrum r ∧
            IsGreatest ((dirichlet μ W (adjointsOf B)).formRates (dominant (adjointsOf B)) p) r ∧
            IsGreatest (smoothRates W μ p) r) := by
  let _ := h.nontrivial_model
  exact (h.localFlows V).compact_dg b h g

end SmoothDensity
end VectorForm
end
end LiYau
