/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoFunctions
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # Spatial cutoffs for the local Itô formula

Compact spatial support gives bounded derivatives; the cutoff agrees with
the original function inside its inner ball, as used in [BI-3.4a].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- Spatially compact support on a common compact set gives uniform
bounds on the gradient and Hessian over the closed time horizon. This
is the boundedness used at the first stage of [BI-3.4a]. -/
theorem C12Function.bounds_of_uniform_spatial_support
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : C12Function ι T)
    (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K)
    (hsupport : ∀ u : Set.Iic T, ∀ x ∉ K, F.toFun (u.val : ℝ) x = 0) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      (∀ u x, ‖F.gradient u x‖ ≤ C) ∧
      ∀ u x, ‖spatialHessian
        ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩ u x‖ ≤ D := by
  have ht (u : Set.Iic T) : tsupport (F.toFun (u.val : ℝ)) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (hsupport u x hxK)
  have hg (u : Set.Iic T) (x) (hx : x ∉ K) : F.gradient u x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun hx' => hx (ht u hx'))
  have hh (u : Set.Iic T) (x) (hx : x ∉ K) : spatialHessian
      ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩ u x = 0 :=
    fderiv_of_notMem_tsupport ℝ
      (fun hx' => hx ((tsupport_fderiv_subset ℝ).trans (ht u) hx'))
  have hcompact : IsCompact ((Set.univ : Set (Set.Iic T)) ×ˢ K) := isCompact_univ.prod hK
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn F.continuous_gradient.continuousOn
  let H : Set.Iic T × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    fun z => spatialHessian ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩ z.1 z.2
  have hH : Continuous H := F.spatialC2.2
  have hHnorm : Continuous (fun z => ‖H z‖) := Continuous.norm (f := H) hH
  obtain ⟨D, hD⟩ := hcompact.exists_bound_of_continuousOn hHnorm.continuousOn
  refine ⟨max C 0, max D 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro u x
    by_cases hx : x ∈ K
    · exact (hC (u, x) ⟨Set.mem_univ _, hx⟩).trans (le_max_left _ _)
    · rw [hg u x hx, norm_zero]
      exact le_max_right _ _
  · intro u x
    by_cases hx : x ∈ K
    · have hb : ‖spatialHessian
          ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩ u x‖ ≤ D := by
        change ‖H (u, x)‖ ≤ D
        have hb := hD (u, x) ⟨Set.mem_univ _, hx⟩
        change |‖H (u, x)‖| ≤ D at hb
        exact (le_abs_self _).trans hb
      exact hb.trans (le_max_left _ _)
    · rw [hh u x hx, ContinuousLinearMap.opNorm_zero]
      exact le_max_right _ _

/-- A smooth spatial cutoff equal to the original C12 function on the
ball of radius `r`, supported inside radius `r+1`; [BI-3.4a]. -/
noncomputable def C12Function.spatialCutoff
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : C12Function ι T) (r : ℝ) (hr : 0 < r) :
    C12Function ι T :=
  F.mul (C12Function.ofSpatial T
    (ContDiffBump.mk r (r + 1) hr (by linarith) : ContDiffBump (0 : EuclideanSpace ℝ ι))
      (ContDiffBump.contDiff _))

/-- The cutoff has uniform bounds on both spatial derivatives, without
any bound on the original C12 function away from compact sets; [BI-3.4a]. -/
theorem C12Function.spatialCutoff_bounds
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : C12Function ι T) (r : ℝ) (hr : 0 < r) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      (∀ u x, ‖(F.spatialCutoff r hr).gradient u x‖ ≤ C) ∧
      ∀ u x, ‖spatialHessian
        ⟨fun v : Set.Iic T => (F.spatialCutoff r hr).toFun (v.val : ℝ),
          (F.spatialCutoff r hr).spatialC2⟩ u x‖ ≤ D := by
  apply (F.spatialCutoff r hr).bounds_of_uniform_spatial_support
    (Metric.closedBall 0 (r + 1)) (isCompact_closedBall _ _)
  intro u x hx
  have hx' : r + 1 ≤ dist x (0 : EuclideanSpace ℝ ι) :=
    (not_le.mp hx).le
  have hzero := (ContDiffBump.mk r (r + 1) hr (by linarith) :
    ContDiffBump (0 : EuclideanSpace ℝ ι)).zero_of_le_dist hx'
  change F.toFun (u.val : ℝ) x *
    (ContDiffBump.mk r (r + 1) hr (by linarith) : ContDiffBump (0 : EuclideanSpace ℝ ι)) x = 0
  rw [hzero, mul_zero]

/-- Inside the inner cutoff ball the function, its spatial derivative
and its generator agree with the original ones. Thus every term of the
local formula agrees before exiting that ball; [BI-3.4a]. -/
theorem C12Function.spatialCutoff_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (F : C12Function ι T) (r : ℝ) (hr : 0 < r) (u : Set.Iic T)
    (x : EuclideanSpace ℝ ι) (hx : ‖x‖ < r) :
    (F.spatialCutoff r hr).toFun (u.val : ℝ) x = F.toFun (u.val : ℝ) x ∧
      (F.spatialCutoff r hr).gradient u x = F.gradient u x ∧
      ∀ a : Matrix ι ι ℝ, (F.spatialCutoff r hr).generator a u x = F.generator a u x := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ ι) := ⟨r, r + 1, hr, by linarith⟩
  have hb (y : EuclideanSpace ℝ ι) (hy : ‖y‖ ≤ r) : b y = 1 :=
    b.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
  have hloc : (F.spatialCutoff r hr).toFun (u.val : ℝ) =ᶠ[𝓝 x] F.toFun (u.val : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r by
      simpa only [Metric.mem_ball, dist_zero_right] using hx)] with y hy
    change F.toFun (u.val : ℝ) y * b y = F.toFun (u.val : ℝ) y
    have hyr : ‖y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    rw [hb y hyr.le, mul_one]
  have hgrad := hloc.fderiv_eq (𝕜 := ℝ)
  have hhess := (hloc.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  refine ⟨hloc.eq_of_nhds, hgrad, fun a => ?_⟩
  dsimp only [C12Function.generator, spatialHessian]
  rw [hhess]
  change (F.timeDeriv (u.val : ℝ) x * b x + F.toFun (u.val : ℝ) x * 0) + _ = _
  rw [hb x hx.le, mul_one, mul_zero, add_zero]

end PathLaws

end
