/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Smooth.IntegralAll
public import LeanPool.LiYau.Lie.Horizontal

/-! # Smoothing the left convolution against compactly supported smooth data -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
open scoped Pointwise
variable [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsLocallyFiniteMeasure μ] {w : X → ℝ} {K : Set X}

theorem compact_smooth_translate (c : CMDiff ∞ f) (k : IsCompact K) (i : Continuous w) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => ∫ y in K, w y * f (x*y) ∂μ) := by
  intro x
  rw [contMDiffAt_iff_source]
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_contDiffAt]
  apply compact_integral_smooth (I:=I) (g:=fun z y => f ((extChartAt I x).symm z * y))
    (isOpen_extChartAt_target (I:=I) x) k k.measure_lt_top.ne i (mem_extChartAt_target x)
  intro z hz y _
  have j : ContMDiffAt 𝓘(ℝ,E) I ∞ (extChartAt I x).symm z :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target (I:=I) x).mem_nhds hz)
  exact (c _).comp (z,y) ((j.comp (z,y) contMDiffAt_fst).mul contMDiffAt_snd)

theorem smooth_translate [IsTopologicalGroup X] [LocallyCompactSpace X]
    (c : CMDiff ∞ f) (k : HasCompactSupport f) (i : Continuous w) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => ∫ y, w y * f (x*y) ∂μ) := by
  intro x
  obtain ⟨S,a,b⟩ := exists_compact_mem_nhds x
  let K := S⁻¹ * tsupport f
  have l : IsCompact K := a.inv.mul k.isCompact
  apply (compact_smooth_translate (μ:=μ) c l i x).congr_of_eventuallyEq
  filter_upwards [b] with z hz
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have j : z*y ∉ tsupport f := fun h => hy ⟨z⁻¹,inv_mem_inv.mpr hz,z*y,h,inv_mul_cancel_left _ _⟩
  rw [image_eq_zero_of_notMem_tsupport j,mul_zero]

end
end LiYau
