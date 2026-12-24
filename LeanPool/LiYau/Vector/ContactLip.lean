/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import LeanPool.LiYau.Vector.Combination
public import LeanPool.LiYau.Vector.Control
public import LeanPool.LiYau.Vector.Contact

/-! # Distance Lipschitz functions satisfy the smooth contact inequality -/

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
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}

variable [I.Boundaryless] [FiniteDimensional ℝ E]

theorem curve (V : ι → Field I X) (a : ι → ℝ) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ∀ᶠ t in 𝓝 0, Velocity V γ t a := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have j := (combine V (fun i _ => a i) (fun _ => contMDiff_const)).property.of_le
    (show (1:WithTop ℕ∞) ≤ ∞ by simp)
  exact exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0 (j x)

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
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

theorem ControlDistance.contact (h : ControlDistance V) (l : LipschitzWith 1 f) :
    Contact V f := by
  intro x g c q a k
  obtain ⟨γ,rfl,e⟩ := curve V (-a) x
  have y := (Velocity.apply e.self_of_nhds c).tendsto_slope_zero_right
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib] at y
  apply neg_le_neg_iff.mp
  apply ge_of_tendsto y
  have b : ∀ᶠ t in 𝓝 (0:ℝ), (f-g) (γ t) ≤ (f-g) (γ 0) :=
    (HasMFDerivAt.continuousAt e.self_of_nhds).eventually q
  filter_upwards [short_arc e (by simpa using k),self_mem_nhdsWithin,
    b.filter_mono nhdsWithin_le_nhds] with t ht p j
  have i : dist (γ 0) (γ t) ≤ t := (h _ _).1 ht
  have z := l.dist_le_mul (γ 0) (γ t)
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at z
  rw [smul_eq_mul,zero_add,le_inv_mul_iff₀ (show 0 < t from p)]
  simp only [Pi.sub_apply,Function.comp_apply] at j ⊢
  linarith [(le_abs_self _).trans (z.trans i)]

end VectorForm
end
end LiYau
