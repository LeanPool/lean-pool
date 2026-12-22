/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Hormander
public import LeanPool.LiYau.Vector.CompactEuclidean
public import LeanPool.LiYau.Vector.WeightedInputs

/-! # Consequences of the proved parabolic regularity theorem -/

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

omit [I.Boundaryless] in
theorem bracket_hypoelliptic (b : ∀ x, BracketRank V x) :
    Hypoelliptic μ V (h.correction V) := by
  let _ := h.nontrivial_model
  let _ := h.locallyFinite
  let _ := h.full
  exact h.hypoelliptic (h.correction_spec V) b (hormander ν ι)

theorem compact_dg08 [CompactSpace X]
    (b : ∀ x, BracketRank V x)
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
            IsGreatest (smoothRates W μ p) r :=
  h.compact_euclidean b (hormander ν ι) g

end SmoothDensity
end VectorForm
end
end LiYau

namespace LiYau.VectorForm
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι]

variable {κ : Type*} [Fintype κ] [Nonempty κ]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))

theorem weighted_dg08 (V : ι → Field M Z) (σ : κ → ℕ) (j : ∀ i, 0 < σ i)
    (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (b : BracketRank V 0)
    (g : DG08 (Z × (ℝ × ℝ)) (paddedFamily Z ι)) :
    letI := (d.accessible (realCoordinates κ) j b).metric
    let W : ι → Field M Z := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧
      ∃ B : ∀ i, Adjoint ν (W i) ((0 : ι → Z → ℝ) i),
        ∃ p δ N, 1 ≤ δ ∧ 0 < N ∧ AllScales W δ N ∧ Estimates B p δ N :=
  weighted_euclidean_inputs V σ j d b (hormander ν ι) g

end
end LiYau.VectorForm
