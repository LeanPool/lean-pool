/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import LeanPool.LiYau.Lie.Control

/-! # Testing smooth Lipschitz functions along constant horizontal controls -/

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
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}
variable [I.Boundaryless] [FiniteDimensional ℝ E]

theorem curve (V : ι → GroupLieAlgebra I X) (a : ι → ℝ) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ∀ᶠ t in 𝓝 0, Velocity V γ t a := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
  have j := (contMDiff_mulInvariantVectorField (∑ i, a i • V i)).of_le
    (show 1 ≤ minSmoothness ℝ 2 by simp)
  exact exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0 (j x)

omit [I.Boundaryless] [FiniteDimensional ℝ E] [LieGroup I ∞ X] in
theorem short_arc (h : ∀ᶠ t in 𝓝 0, Velocity V γ t a) (k : (∑ i, a i ^ 2) ≤ 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Travel V (γ 0) (γ t) t := by
  obtain ⟨r,p,l⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with t ht j
  have b (s) (i : s ∈ Icc 0 t) : Velocity V γ s a := by
    apply l
    simpa [mem_ball,Real.dist_eq,abs_of_nonneg i.1] using i.2.trans_lt j
  exact Travel.arc (show 0 < t from ht).le (fun s i =>
    (HasMFDerivAt.continuousAt (b s i)).continuousWithinAt)
    (fun s i => ⟨a,k,b s (Ioo_subset_Icc_self i)⟩)

theorem ControlDistance.direction (h : ControlDistance V) (c : CMDiff ∞ f)
    (l : LipschitzWith 1 f) (x : X) (k : (∑ i, a i ^ 2) ≤ 1) :
    ∑ i, a i * horizontal (V i) f x ≤ 1 := by
  obtain ⟨γ,rfl,e⟩ := curve V a x
  have y := (Velocity.apply e.self_of_nhds c).tendsto_slope_zero_right
  apply le_of_tendsto y
  filter_upwards [short_arc e k,self_mem_nhdsWithin] with t ht p
  have i : dist (γ 0) (γ t) ≤ t := (h _ _).1 ht
  have j := l.dist_le_mul (γ t) (γ 0)
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_comm] at j
  rw [smul_eq_mul,zero_add,inv_mul_le_iff₀ (show 0 < t from p),mul_one]
  exact (le_abs_self _).trans (j.trans i)

theorem ControlDistance.unit (h : ControlDistance V) (c : CMDiff ∞ f)
    (l : LipschitzWith 1 f) (x : X) : horizontalPair V f f x ≤ 1 := by
  let g := fun i => horizontal (V i) f x
  let M := ∑ i, g i ^ 2
  change (∑ i, g i * g i) ≤ 1
  simp only [← sq]
  change M ≤ 1
  by_contra! p
  have u : 0 < M := zero_lt_one.trans p
  have k : (∑ i, (g i / √M)^2) ≤ 1 := by
    simp only [div_pow,← Finset.sum_div,Real.sq_sqrt u.le]
    exact (div_self u.ne').le
  have y : (∑ i, g i / √M * g i) ≤ 1 := h.direction c l x k
  simp only [div_mul_eq_mul_div,← sq,← Finset.sum_div] at y
  have b : M ≤ √M := by simpa only [one_mul] using! (div_le_iff₀ (sqrt_pos.mpr u)).mp y
  nlinarith [sq_sqrt u.le]

end Horizontal
end
end LiYau
