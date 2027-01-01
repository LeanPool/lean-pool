/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import LeanPool.LiYau.Vector.ACChart
public import LeanPool.LiYau.Vector.Chart
public import LeanPool.LiYau.RightComparison

/-! # The integral upper gradient inequality on absolutely continuous paths -/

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
variable {y z : X} {r : ℝ} {a : ι → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}
open LiYau.Envelope
variable {K T : Set X} {L : ι → ℝ} {γ : ℝ → X} {u w : ℝ}
variable {σ : ℝ → ℝ} {a b : ℝ}

variable [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X]

theorem ACPath.upper (h : ACPath V γ σ 0 1) (q : Continuous f) (p : Contact V f) :
    f (γ 0) - f (γ 1) ≤ ∫ t in (0:ℝ)..1, σ t := by
  let G := fun z => f (γ z) + ∫ t in (0:ℝ)..z, σ t
  have C : ContinuousOn G (Icc 0 1) :=
    (q.comp_continuousOn h.continuous).add
      ((intervalIntegral.continuousOn_primitive_interval' h.integrable left_mem_uIcc).mono
        Icc_subset_uIcc)
  suffices G 0 ≤ G 1 by
    simp [G] at this
    linarith
  by_contra! R
  obtain ⟨ε,j,e⟩ := exists_between (sub_pos.mpr R)
  have z : G 0 + ε*0 ≤ G 1 + ε*1 := by
    apply compare_right zero_le_one C
    intro u hu
    obtain ⟨φ,K,L,c,k,m,i,l⟩ := neighborhood V (γ u) toEuclidean
    obtain ⟨T,t,v,s⟩ := exists_compact_subset isOpen_interior m
    have d : ∀ᶠ z in 𝓝 u, z ∈ Icc (0:ℝ) 1 → γ z ∈ T :=
      eventually_nhdsWithin_iff.mp
        (h.continuous u (Ico_subset_Icc_self hu) (mem_interior_iff_mem_nhds.mp v))
    obtain ⟨δ,pδ,g⟩ := Metric.mem_nhds_iff.mp d
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u pδ),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu.2)] with w hw ow ew
    have a : u < w := hw
    have J : Icc u w ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hu.1 ew.le
    have B : MapsTo γ (Icc u w) T := by
      intro z hz
      refine g (Metric.mem_ball.mpr ?_) (J hz)
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
      exact lt_of_le_of_lt (sub_le_sub_right hz.2 _) ((le_abs_self _).trans_lt
        (by simpa [mem_ball,Real.dist_eq] using ow : |w-u| < δ))
    have r := h.restrict a.le J
    have y := r.chart c k ⟨_,interior_subset m⟩ t s i l B q p
    have o := h.restrict hu.1 (Icc_subset_Icc le_rfl hu.2.le)
    have E := intervalIntegral.integral_add_adjacent_intervals o.integrable r.integrable
    unfold G
    linarith [mul_lt_mul_of_pos_left a j]
  linarith

theorem SubunitDistance.upper (h : SubunitDistance V) (q : Continuous f) (p : Contact V f) :
    LipschitzWith 1 f := by
  have l (x y : X) : f x - f y ≤ dist x y := by
    apply (h x y).2
    rintro _ ⟨γ,σ,k,rfl,rfl,rfl⟩
    exact k.upper q p
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  exact ⟨by linarith [l y x,dist_comm x y],l x y⟩

end VectorForm
end
end LiYau
