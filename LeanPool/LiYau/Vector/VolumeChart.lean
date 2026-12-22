/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.VolumeGerm
public import LeanPool.LiYau.Vector.DensityChart

/-! # Local flattening of the reference measure in the DG appendix -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm
noncomputable section
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
local notation "J" => 𝓘(ℝ,E)

omit [BorelSpace X] [IsManifold I ∞ X] in
theorem DensityChart.flatten (h : DensityChart I μ ν e ρ)
    (F : OpenPartialHomeomorph E E) (s : F.source ⊆ e.target)
    (c : ContDiff ℝ ∞ F) (d : ∀ y ∈ F.target, ContDiffAt ℝ ∞ F.symm y)
    (j : ∀ y ∈ F.source, (fderiv ℝ F y).det = ρ y) :
    DensityChart I μ ν (e.trans F) (fun _ => 1) := by
  refine ⟨fun x i => (c.contMDiff _).comp x (h.forward x i.1),
    fun y i => (h.inverse _ i.2).comp y (d y i.1).contMDiffAt,
    fun _ _ => contDiffAt_const,fun _ _ => one_pos,?_⟩
  intro f a k m
  have t : (e.trans F).target = F.target := by
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_eq_self_of_subset_left fun y i => s (F.map_target i)
  rw [h.integral f a k (fun y i => (m i).1),t,
    integral_target_eq_integral_abs_det_fderiv_smul ν (f':=fderiv ℝ F) (f:=F)
      (fun z _ => (c.differentiable (by simp) z).hasFDerivAt)]
  rw [← integral_indicator e.open_target.measurableSet,
    ← integral_indicator F.open_source.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases i : z ∈ F.source
  · rw [indicator_of_mem (s i),indicator_of_mem i,j z i,abs_of_pos (h.positive _ (s i)),
      smul_eq_mul,one_mul]
    change ρ z * f (e.symm z) = ρ z * f (e.symm (F.symm (F z)))
    rw [F.left_inv i]
  rw [indicator_of_notMem i]
  by_cases b : z ∈ e.target
  · have l : f (e.symm z) = 0 := by
      by_contra g
      have q : e (e.symm z) ∈ F.source := (m (subset_tsupport f g)).2
      exact i (by rwa [e.right_inv b] at q)
    rw [indicator_of_mem b,l,mul_zero]
  rw [indicator_of_notMem b]

omit [BorelSpace X] [IsManifold I ∞ X] in
theorem SmoothDensity.volume_chart [Nontrivial E] (h : SmoothDensity I μ ν) (x : X) :
    ∃ e : OpenPartialHomeomorph X E, DensityChart I μ ν e (fun _ => 1) ∧ x ∈ e.source := by
  obtain ⟨e,ρ,b,i⟩ := h x
  obtain ⟨F,u,s,_,c,d,j⟩ := volume_germ e.open_target (e.map_source i) b.smooth b.positive
  exact ⟨_,b.flatten F s c d j,⟨i,u⟩⟩

end
end LiYau.VectorForm
