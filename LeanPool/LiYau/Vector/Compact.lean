/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.SmoothRate
public import LeanPool.LiYau.Vector.CompactWeak

/-! # Kernel and positive weak Li–Yau with optimal smooth and form decay on compact manifolds -/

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
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {A : ι → X → ℝ} (B : ∀ i, Adjoint μ (V i) (A i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
variable (K : FormData.IsDirichlet.Kernel (dirichlet μ V (adjointsOf B)) p)
include B K
variable [I.Boundaryless]
variable [CompactSpace X]
open Kernel

omit [I.Boundaryless] [CompactSpace X] in
theorem kernel_pointwise (q : SmoothRows I p) (b : (hV).HasLY dV p M 0 δ)
    (j : 0 < t) (x y : X) : LogBound V (fun s => p s x) t y δ M := by
  let f := fun z => Real.log (p t x z)
  have c : CMDiff ∞ f := fun z =>
    (Real.contDiffAt_log.mpr (K.pos _ j x z).ne').contMDiffAt.comp z (q x _ j z).space
  have g : CMDiff ∞ (dt (fun s => p s x) t) := fun z => (q x _ j z).dt.space
  have l := g.continuous.div (show CMDiff ∞ (p t x) from fun z =>
    (q x _ j z).space).continuous (fun z => (K.pos t j x z).ne')
  have e : ∀ᵐ z ∂μ, horizontalPair V f f z -
      δ * (dt (fun s => p s x) t z / p t x z) ≤ M / t := by
    filter_upwards [gamma_smooth D c,b t j x] with z hz h
    rw [← hz,sub_le_iff_le_add']
    rwa [add_zero] at h
  unfold LogBound
  rw [((q x _ j y).time.log (K.pos _ j x y).ne').deriv]
  exact closure_minimal Subset.rfl (isClosed_le
    ((horizontalPair_continuous V c c).sub (continuous_const.mul l)) continuous_const)
      (Measure.dense_of_ae e y)

theorem compact_estimates [Nontrivial X] (q : SmoothKernel I p)
    (e : SubunitDistance V) (l : LocalInterior V A) :
    (∃ δ M, 1 ≤ δ ∧ 0 < M ∧ (hV).HasLY dV p M 0 δ ∧
      (∀ t > 0, ∀ x y, LogBound V (fun s => p s x) t y δ M) ∧
      ∀ T u, (form μ V).PositiveWeak T u → ∃ w, (hV).SolutionLY dV T M 0 δ u w) ∧
    ∃ r : ℝ, IsLeast (form μ V).positiveSpectrum r ∧
      IsGreatest ((hV).formRates dV p) r ∧ IsGreatest (smoothRates V μ p) r := by
  obtain ⟨⟨δ,M,j,k,b,w⟩,r,i,u⟩ := compact_weak B K q.rows e l
  exact ⟨⟨δ,M,j,k,b,fun _ h => kernel_pointwise B K q.rows b h,w⟩,
    r,i,u,by rwa [smooth_rates B K q]⟩

end VectorForm
end
end LiYau
