/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.KernelBound
public import LeanPool.LiYau.Vector.ACIntrinsic
public import LeanPool.LiYau.Form.SharpDecay

/-! # Compact manifold kernel and weak solution estimates with sharp spectral rate -/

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

theorem compact_weak [CompactSpace X] [Nontrivial X] (q : SmoothRows I p)
    (e : SubunitDistance V) (l : LocalInterior V A) :
    (∃ δ M, 1 ≤ δ ∧ 0 < M ∧ (hV).HasLY dV p M 0 δ ∧
      ∀ T u, (form μ V).PositiveWeak T u → ∃ w, (hV).SolutionLY dV T M 0 δ u w) ∧
    ∃ r : ℝ, IsLeast (form μ V).positiveSpectrum r ∧ IsGreatest ((hV).formRates dV p) r := by
  obtain ⟨r,M,δ,hr,m,k,b⟩ := kernel_small B K q l.local_ly
  have y := e.intrinsic D
  have i : 0 < δ := zero_lt_one.trans_le k
  obtain ⟨⟨N,j,u⟩,s⟩ := Kernel.compact_abstract (hV) dV y K m.le le_rfl i hr b
  exact ⟨⟨δ,N,k,j,u,fun _ _ h => intrinsic_compact_LY (hV) dV y K i u h⟩,s⟩

end VectorForm
end
end LiYau
