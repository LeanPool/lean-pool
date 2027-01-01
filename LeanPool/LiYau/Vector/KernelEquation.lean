/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Laplacian

/-! # From smoothness of heat kernel rows to their classical heat equation -/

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

/-- Joint smoothness in time and the second spatial argument, at positive times.
There is no equation or derivative estimate in this condition. -/
def SmoothRows (I : ModelWithCorners ℝ E H) (p : ℝ → X → X → ℝ) :=
  ∀ x t, 0 < t → ∀ y, Joint I (fun s => p s x) t y

variable (K : FormData.IsDirichlet.Kernel (dirichlet μ V (adjointsOf B)) p)
include B K

omit [SigmaFinite μ] in
theorem kernel_equation (q : SmoothRows I p) (x : X) (j : 0 < t) :
    dt (fun s => p s x) t = laplace V A (p t x) := by
  apply laplacian_pointwise (f:=p t x) B (fun y => (q x _ j y).space)
  · exact (show CMDiff ∞ (dt (fun s => p s x) t) from
      fun y => (q x _ j y).dt.space).continuous
  exact FormData.IsDirichlet.Kernel.laplacian_deriv (hV) K j x

omit [SigmaFinite μ] in
theorem kernel_caloric (q : SmoothRows I p) (x : X) :
    Caloric V A (fun s => p s x) (Ioi 0 ×ˢ univ) := by
  rintro ⟨t,y⟩ ⟨i,_⟩
  filter_upwards [(continuous_fst.tendsto (t,y)).eventually (lt_mem_nhds (show 0
    < t from i))] with z hz
  exact ⟨(q x z.1 hz z.2).self_of_nhds,congrFun (kernel_equation B K q x hz) z.2⟩

end VectorForm
end
end LiYau
