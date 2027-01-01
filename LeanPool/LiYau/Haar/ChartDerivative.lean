/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import LeanPool.LiYau.Smooth.Parameter

/-! # Uniform Jacobian control for left multiplication near the identity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff Pointwise
namespace LiYau
noncomputable section
namespace HaarChart
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X] [I.Boundaryless]
  [FiniteDimensional ℝ E]

/-- Left translation expressed in the manifold chart at the group identity. -/
def shift (I : ModelWithCorners ℝ E H) (x : X) (z : E) :=
  let e := extChartAt I (1:X)
  e (x * e.symm z)

omit [FiniteDimensional ℝ E] in
theorem shift_near :
    let e := extChartAt I (1:X)
    ∃ U ∈ 𝓝 (e 1), ∃ W ∈ 𝓝 (1:X), U ⊆ e.target ∧
      ∀ x ∈ W, ∀ z ∈ U, x * e.symm z ∈ e.source ∧ DifferentiableAt ℝ (shift I x) z ∧
        |(fderiv ℝ (shift I x) z).det| ∈ Ioo (1/2:ℝ) 2 := by
  intro e
  let F := fun z (x : X) => shift I x z
  have a : e.symm (e 1) = 1 := e.left_inv (mem_extChartAt_source _)
  have b : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm (e 1) :=
    (contMDiffOn_extChartAt_symm _).contMDiffAt (extChartAt_target_mem_nhds _)
  have m : ContMDiffAt (𝓘(ℝ,E).prod I) I ∞ (fun p => p.2 * e.symm p.1) (e 1,1) :=
    contMDiffAt_snd.mul (b.comp (f:=Prod.fst) (e 1,1) contMDiffAt_fst)
  have c : ContMDiffAt (𝓘(ℝ,E).prod I) 𝓘(ℝ,E) ∞ F.uncurry (e 1,1) := by
    have y : ContMDiffAt I 𝓘(ℝ,E) ∞ e (1 * e.symm (e 1)) := by
      rw [one_mul,a]
      exact contMDiffAt_extChartAt
    exact y.comp (g:=e) (f:=fun p : E × X => p.2 * e.symm p.1) (e 1,1) m
  have d : ContinuousAt (fun q : E × X => |(fderiv ℝ (shift I q.2) q.1).det|) (e 1,1) :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (smooth_partial c).continuousAt).abs
  have h : shift I (1:X) =ᶠ[𝓝 (e 1)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I:=I) (1:X)] with z hz
    change e (1 * e.symm z) = z
    rw [one_mul,e.right_inv hz]
  have j : |(fderiv ℝ (shift I (1:X)) (e 1)).det| ∈ Ioo (1/2:ℝ) 2 := by
    rw [h.fderiv_eq,fderiv_id]
    norm_num [ContinuousLinearMap.det]
  have k := d.eventually (isOpen_Ioo.mem_nhds j)
  have s : ∀ᶠ q : E × X in 𝓝 (e 1,1), q.2 * e.symm q.1 ∈ e.source :=
    m.continuousAt.eventually (by
      dsimp only
      rw [one_mul,a]
      exact extChartAt_source_mem_nhds _)
  have t := k.and s
  rw [nhds_prod_eq] at t
  obtain ⟨U,u,W,w,l⟩ := mem_prod_iff.mp t
  refine ⟨U ∩ interior e.target,inter_mem u (interior_mem_nhds.mpr (extChartAt_target_mem_nhds _)),
    W,w,inter_subset_right.trans interior_subset,?_⟩
  intro x hx z hz
  obtain ⟨j,r⟩ := l (show (z,x) ∈ U ×ˢ W from ⟨hz.1,hx⟩)
  refine ⟨r,?_,j⟩
  have g : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm _).contMDiffAt (mem_interior_iff_mem_nhds.mp hz.2)
  have y : ContMDiffAt I 𝓘(ℝ,E) ∞ e (x * e.symm z) :=
    contMDiffOn_extChartAt.contMDiffAt
      ((chartAt H (1 : X)).open_source.mem_nhds (by simpa [e, extChartAt_source] using r))
  exact (contMDiffAt_iff_contDiffAt.mp
    (y.comp (g := e) (f := fun w => x * e.symm w) z
      (contMDiffAt_const.mul g))).differentiableAt (by simp)

end HaarChart
end
end LiYau
