/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartParts
public import LeanPool.LiYau.Vector.DensityMeasure
public import LeanPool.LiYau.Vector.PartsGlue
public import LeanPool.LiYau.Vector.Generator
public import LeanPool.LiYau.Vector.ACIntrinsic

/-! # The intrinsic horizontal form directly from a smooth positive density -/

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

namespace SmoothDensity
variable (h : SmoothDensity I μ ν)

include h

theorem adjoint (v : Field I X) : ∃ A : X → ℝ, CMDiff ∞ A ∧ Adjoint μ v A := by
  have := h.locallyFinite
  have := h.full
  apply glue_adjoint
  intro x
  obtain ⟨e,ρ,r,a⟩ := h x
  exact ⟨e.source,DensityChart.negativeDiv e ρ v,e.open_source,a,r.negativeDiv_smooth v,
    fun _ c k s => r.parts v c k s⟩

omit [Fintype ι] in
theorem adjoints (V : ι → Field I X) : HasAdjoints μ V :=
  fun i => ⟨_,(h.adjoint (V i)).choose_spec.2⟩

theorem regular_form (V : ι → Field I X) : (form μ V).IsDirichlet := by
  have := h.locallyFinite
  exact dirichlet μ V (h.adjoints V)

theorem operator (V : ι → Field I X) :
    ∃ A : ι → X → ℝ, (∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i)) ∧
      ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f →
        (form μ V).Laplacian f (laplace V A f) := by
  have := h.locallyFinite
  choose A c d using fun i => h.adjoint (V i)
  exact ⟨A,fun i => ⟨c i,d i⟩,fun _ b k => generator V A d b k⟩

/-- Smooth global field case of the intrinsic identification, starting with the
density in coordinates and the polar subunit metric. -/
theorem intrinsic [I.Boundaryless] (m : SubunitDistance V) :
    letI := h.locallyFinite
    ∃ d : (h.regular_form V).EnergyDominant, (h.regular_form V).Intrinsic d ∧
      (∀ f : X → ℝ, (h.regular_form V).Admissible d f ↔ LipschitzWith 1 f) ∧
      ∀ f : X → ℝ, CMDiff ∞ f →
        (h.regular_form V).localGamma d f =ᵐ[μ] horizontalPair V f f := by
  have := h.locallyFinite
  have := h.full
  exact ⟨dominant (h.adjoints V),m.intrinsic (h.adjoints V),
    fun _ => m.admissible_iff (h.adjoints V),fun _ c => gamma_smooth (h.adjoints V) c⟩

end SmoothDensity

end VectorForm
end
end LiYau
