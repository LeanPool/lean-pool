/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.StrongKernel
public import LeanPool.LiYau.Vector.BracketKernel
public import LeanPool.LiYau.Vector.WeightedKernel

/-! # The jointly smooth heat kernel for a compact smooth bracket-generating system -/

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

theorem compact_smooth_kernel [CompactSpace X]
    (b : ∀ x, BracketRank V x) :
    let A := h.correction V
    letI := h.locallyFinite
    letI := ((h.localFlows V).accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ WeakRegular μ W ∧
      ∃ B : ∀ i, Adjoint μ (W i) (A i),
        ∃ p, (dirichlet μ W (adjointsOf B)).Kernel p ∧ SmoothKernel I p := by
  let _ := h.locallyFinite
  let _ := h.full
  obtain ⟨w,q,B,p,K,_⟩ := h.compact_kernel b
  let _ := ((h.localFlows V).accessible b).metric
  exact ⟨w,q,B,p,K,q.smooth_kernel B K⟩

end SmoothDensity
end VectorForm
end
end LiYau

/-! # The jointly smooth heat kernel for a weighted homogeneous system without interior estimates -/
open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι]

variable {κ : Type*} [Fintype κ]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))

theorem weighted_smooth_kernel (V : ι → Field M Z) (σ : κ → ℕ) (j : ∀ i, 0 < σ i)
    (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (b : BracketRank V 0) :
    letI m := (d.accessible (realCoordinates κ) j b).metric
    let W : ι → Field M Z := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ @ProperSpace Z m.toPseudoMetricSpace ∧ WeakRegular ν W ∧
      ∃ B : ∀ i, Adjoint ν (W i) ((0 : ι → Z → ℝ) i),
        ∃ p, (dirichlet ν W (adjointsOf B)).Kernel p ∧ SmoothKernel M p := by
  obtain ⟨w,r,q,B,p,K,_⟩ := weighted_kernel V σ j d b
  let _ := (d.accessible (realCoordinates κ) j b).metric
  exact ⟨w,r,q,B,p,K,q.smooth_kernel B K⟩

end
end LiYau.VectorForm
