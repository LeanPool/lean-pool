/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.KernelSmooth

/-! # Smooth heat averages of compactly supported data on a possibly noncompact manifold -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
  {p : ℝ → X → X → ℝ} {t : ℝ} {f : X → ℝ}
local notation "S" => 𝓘(ℝ,ℝ)

theorem SmoothKernel.heat_compact [I.Boundaryless] (q : SmoothKernel I p)
    (ht : 0 < t) (i : Continuous f) (k : HasCompactSupport f) :
    CMDiff ∞ (fun z => ∫ y, p t z y * f y ∂μ) := by
  have a : ContMDiff (I.prod I) S ∞ (fun z : X × X => p t z.1 z.2) :=
    fun z => (q _ ht z.1 z.2).comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  have e : (fun z => ∫ y, p t z y * f y ∂μ) =
      fun z => ∫ y in tsupport f, p t z y * f y ∂μ := by
    funext z
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero])).symm
  rw [e]
  intro x
  rw [contMDiffAt_iff_source]
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_contDiffAt]
  have h := compact_integral_smooth (I:=I) (μ:=μ)
    (g:=fun z y => p t ((extChartAt I x).symm z) y)
    (isOpen_extChartAt_target (I:=I) x) k.isCompact
    (k.isCompact.measure_lt_top.ne) i (mem_extChartAt_target x)
  simp only [smul_eq_mul] at h
  simp_rw [mul_comm (f _)] at h
  apply h
  intro z hz y _
  have j : ContMDiffAt 𝓘(ℝ,E) I ∞ (extChartAt I x).symm z :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target (I:=I) x).mem_nhds hz)
  exact (a _).comp (z,y) ((j.comp (z,y) contMDiffAt_fst).prodMk contMDiffAt_snd)

end VectorForm
end
end LiYau
