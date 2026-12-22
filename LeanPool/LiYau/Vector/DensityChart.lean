/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Distribution
public import LeanPool.LiYau.Vector.Euclidean

/-! # Smooth reference densities and compactly supported coordinate tests -/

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

/-- Local integral representation of μ in a smooth chart. The reference measure ν
will be any additive Haar measure on the model vector space. -/
structure DensityChart (I : ModelWithCorners ℝ E H) (μ : Measure X) (ν : Measure E)
    (e : OpenPartialHomeomorph X E) (ρ : E → ℝ) : Prop where
  forward : ∀ x ∈ e.source, ContMDiffAt I 𝓘(ℝ,E) ∞ e x
  inverse : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm z
  smooth : ∀ z ∈ e.target, ContDiffAt ℝ ∞ ρ z
  positive : ∀ z ∈ e.target, 0 < ρ z
  integral : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
    (∫ x, f x ∂μ) = ∫ z in e.target, ρ z * f (e.symm z) ∂ν

/-- Every point admits a chart in which the measure has a smooth density. -/
def SmoothDensity (I : ModelWithCorners ℝ E H) (μ : Measure X) (ν : Measure E) : Prop :=
  ∀ x : X, ∃ e ρ, DensityChart I μ ν e ρ ∧ x ∈ e.source

/-- The expression of a test function in the chart, extended by zero outside the target. -/
def chartTest (e : OpenPartialHomeomorph X E) (f : X → ℝ) : E → ℝ :=
  e.target.indicator (f ∘ e.symm)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace E] [BorelSpace E] in
theorem chart_support (k : HasCompactSupport f) (s : tsupport f ⊆ e.source) :
    HasCompactSupport (chartTest e f) ∧ tsupport (chartTest e f) ⊆ e.target := by
  have p := k.isCompact.image_of_continuousOn (e.continuousOn.mono s)
  have r : tsupport (chartTest e f) ⊆ e '' tsupport f := by
    apply closure_minimal _ p.isClosed
    intro z hz
    by_cases h : z ∈ e.target
    · exact ⟨e.symm z,subset_tsupport _ (by
        intro j; exact hz (by simp [chartTest,h,j])),e.right_inv h⟩
    exact (hz (by simp [chartTest,h])).elim
  exact ⟨p.of_isClosed_subset (isClosed_tsupport _) r,
    r.trans (image_subset_iff.mpr fun _ h => e.map_source (s h))⟩

namespace DensityChart
variable (h : DensityChart I μ ν e ρ)
include h
omit [BorelSpace X] [BorelSpace E] [IsManifold I ∞ X] [FiniteDimensional ℝ E]

theorem test_smooth (c : CMDiff ∞ f) (k : HasCompactSupport f) (s : tsupport f ⊆ e.source) :
    ContDiff ℝ ∞ (chartTest e f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases i : z ∈ e.target
  · have j := ((c _).comp _ (h.inverse _ i)).contDiffAt
    apply j.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds i] with y hy
    exact indicator_of_mem hy _
  have p := mt (@(chart_support k s).2 z) i
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp p)

end DensityChart

end VectorForm
end
end LiYau
