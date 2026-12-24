/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.ChartDerivative

/-! # Differentiating the total mass under right translations -/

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
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [μ.Regular]
open scoped Pointwise
namespace Horizontal

omit [LieGroup I ∞ X] [IsTopologicalGroup X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem off (v : GroupLieAlgebra I X) (j : x ∉ tsupport f) : horizontal v f x = 0 := by
  rw [horizontal_congr v (notMem_tsupport_iff_eventuallyEq.mp j)]
  simp [horizontal,mvfderiv_zero]

/-- The integral of a function translated on the right in identity-chart coordinates. -/
def mass (μ : Measure X) (I : ModelWithCorners ℝ E H) (f : X → ℝ) (z : E) :=
  ∫ y, f (y * (extChartAt I (1:X)).symm z) ∂μ

omit [FiniteDimensional ℝ E] [SecondCountableTopology X]
  [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant] in
theorem mass_derivative (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    let e := extChartAt I (1:X)
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (mass μ I f) L (e 1) ∧
      ∀ v : GroupLieAlgebra I X, L (mvfderiv I e 1 v) = ∫ y, horizontal v f y ∂μ := by
  intro e
  obtain ⟨K,hK,p⟩ := exists_compact_mem_nhds (1:X)
  let S := tsupport f * K⁻¹
  have s : IsCompact S := k.isCompact.mul hK.inv
  let G := fun (z : E) (y : X) => f (y * e.symm z)
  have j (z) (hz : z ∈ e.target) (y : X) :
      ContMDiffAt (𝓘(ℝ,E).prod I) 𝓘(ℝ,ℝ) ∞ G.uncurry (z,y) := by
    have i : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm z :=
      (contMDiffOn_extChartAt_symm (1:X)).contMDiffAt ((isOpen_extChartAt_target _).mem_nhds hz)
    exact (c _).comp (z,y) (contMDiffAt_snd.mul (i.comp _ contMDiffAt_fst))
  have a := compact_derivative (μ:=μ) (f:=G) (isOpen_extChartAt_target (I:=I) (1:X))
    s s.measure_lt_top.ne (continuous_const (y:=(1:ℝ))) (fun z hz y _ => j z hz y)
    (mem_extChartAt_target _)
  simp only [one_smul] at a
  let T := fun y => fderiv ℝ (fun z => G z y) (e 1)
  refine ⟨∫ y in S, T y ∂μ,?_,?_⟩
  · apply a.congr_of_eventuallyEq
    have l : ContinuousAt e.symm (e 1) :=
      ((contMDiffOn_extChartAt_symm (I:=I) (n:=∞) (1:X)).contMDiffAt
        (extChartAt_target_mem_nhds _)).continuousAt
    have q : K ∈ 𝓝 (e.symm (e 1)) := by rw [e.left_inv (mem_extChartAt_source _)];exact p
    filter_upwards [l.preimage_mem_nhds q] with z hz
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact image_eq_zero_of_notMem_tsupport (f:=f) (x:=y*e.symm z) (fun h =>
      hy ⟨y*e.symm z,h,(e.symm z)⁻¹,inv_mem_inv.mpr hz,mul_inv_cancel_right _ _⟩)
  intro v
  have i : Continuous T := continuous_iff_continuousAt.mpr fun y =>
    (smooth_partial (j _ (mem_extChartAt_target _) y)).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  rw [ContinuousLinearMap.integral_apply (i.continuousOn.integrableOn_compact s)]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=S)
    (f:=horizontal v f) (fun y hy => off v (fun h =>
      hy ⟨y,h,(1:X)⁻¹,inv_mem_inv.mpr (mem_of_mem_nhds p),by simp⟩)))
  exact integral_congr_ae (Eventually.of_forall fun y => (chart v c y).symm)

end Horizontal
end
end LiYau
