/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.KernelBound
public import LeanPool.LiYau.Vector.ACIntrinsic
public import LeanPool.LiYau.Form.PositiveLY

/-! # All scales, the kernel and unrestricted positive weak solutions under dilations -/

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
  [μ.Regular] (B : ∀ i, Adjoint μ (V i) ((0 : ι → X → ℝ) i))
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

theorem homogeneous_weak {o : X} (q : SmoothRows I p) (e : SubunitDistance V)
    (d : Expands V o) (l : LocalInterior V 0) :
    ∃ δ M, 1 ≤ δ ∧ 0 < M ∧ AllScales V δ M ∧ (hV).HasLY dV p M 0 δ ∧
      ∀ T > 0, ∀ u, (form μ V).PositiveWeak T u → ∃ w, (hV).SolutionLY dV T M 0 δ u w := by
  let : Nonempty X := ⟨o⟩
  let := d.proper e
  obtain ⟨δ,M,j,k,b⟩ := d.all_scales e l.local_ly
  have H' : (hV).HasLY dV p M 0 δ := by
    intro t ht x
    apply kernel_bound B K q ht x
    have r := kernel_caloric B K q x
    exact b.classical (T:=t+1) (r.mono (fun _ hz => ⟨hz.1.1,hz.2⟩))
      (fun _ hs => K.pos _ hs.1 x) ⟨ht,by linarith⟩
  exact ⟨δ,M,j,k,b,H',fun _ hT _ hu =>
    Kernel.positive_weak_LY (hV) dV (e.intrinsic D) K k le_rfl (zero_lt_one.trans_le j)
      H' hT hu⟩

end VectorForm
end
end LiYau
