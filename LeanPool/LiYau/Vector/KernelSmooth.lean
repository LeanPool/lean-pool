/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.KernelEquation
public import LeanPool.LiYau.Smooth.IntegralAll

/-! # Smooth kernel slices and differentiation of compact heat averages -/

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

/-- Joint smoothness in positive time and both spatial variables of a heat kernel. -/
def SmoothKernel (I : ModelWithCorners ℝ E H) (p : ℝ → X → X → ℝ) :=
  ∀ t, 0 < t → ∀ x y, ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (I.prod I)) S ∞
    (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2) (t,x,y)

omit [MeasurableSpace X] [BorelSpace X] [IsManifold I ∞ X] [FiniteDimensional ℝ E]
    [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem SmoothKernel.rows (q : SmoothKernel I p) : SmoothRows I p := by
  intro x t ht y
  filter_upwards [(continuous_fst.tendsto (t,y)).eventually (lt_mem_nhds ht)] with z hz
  have a : ContMDiffAt P (ModelWithCorners.prod 𝓘(ℝ,ℝ) (I.prod I)) ∞
      (fun z : ℝ × X => (z.1,x,z.2)) z :=
    contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk contMDiffAt_snd)
  exact (q _ hz x z.2).comp z a

omit [SigmaFinite μ] [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E]
    [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem SmoothKernel.heat [I.Boundaryless] [CompactSpace X] (q : SmoothKernel I p)
    (ht : 0 < t) (i : Continuous f) :
    CMDiff ∞ (fun z => ∫ y, p t z y * f y ∂μ) := by
  have a : ContMDiff (I.prod I) S ∞ (fun z : X × X => p t z.1 z.2) :=
    fun z => (q _ ht z.1 z.2).comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  intro x
  rw [contMDiffAt_iff_source]
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_contDiffAt]
  have h := compact_integral_smooth (I:=I)
    (g:=fun z y => p t ((extChartAt I x).symm z) y)
    (isOpen_extChartAt_target (I:=I) x) isCompact_univ
    (measure_ne_top μ _) i (mem_extChartAt_target x)
  simp only [Measure.restrict_univ,smul_eq_mul] at h
  simp_rw [mul_comm (f _)] at h
  apply h
  intro z hz y _
  have j : ContMDiffAt 𝓘(ℝ,E) I ∞ (extChartAt I x).symm z :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target (I:=I) x).mem_nhds hz)
  exact (a _).comp (z,y) ((j.comp (z,y) contMDiffAt_fst).prodMk contMDiffAt_snd)

end VectorForm
end
end LiYau
