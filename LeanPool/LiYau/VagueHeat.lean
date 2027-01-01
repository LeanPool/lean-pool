/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import LeanPool.LiYau.Moment

/-! # Pointwise convergence of heat averages of continuous test functions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped CompactlySupported
namespace LiYau.GradientKernel
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] (G : GradientKernel X) {A Λ δ t : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem test_modulus (f : C_c(X, ℝ)) (x : X) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |f z - f x| ≤ ε + B * dist x z := by
  obtain ⟨r,hr,l⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := x)) ε he
  obtain ⟨b,hb⟩ :=
    f.hasCompactSupport.isCompact.exists_bound_of_continuousOn f.continuous.continuousOn
  have a (z : X) : |f z| ≤ |b| := by
    by_cases hz : f z = 0
    · simp [hz]
    exact (hb z (subset_tsupport _ hz)).trans (le_abs_self _)
  refine ⟨2*|b|/r,by positivity,fun z => ?_⟩
  rcases lt_or_ge (dist x z) r with h|h
  · rw [← Real.dist_eq]
    exact (l (by rwa [dist_comm])).le.trans (le_add_of_nonneg_right (by positivity))
  apply (abs_sub _ _).trans
  have q : 2*|b| ≤ 2*|b|/r*dist x z := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  linarith [a x,a z]

omit [ProperSpace X] in
theorem test_integrable (f : C_c(X, ℝ)) (ht : 0 < t) (x : X) :
    Integrable (fun z => G.p t x z * f z) G.μ := by
  obtain ⟨b,hb⟩ :=
    f.hasCompactSupport.isCompact.exists_bound_of_continuousOn f.continuous.continuousOn
  apply ((G.integrable _ ht x).mul_const |b|).mono'
    ((G.p_cont ht x).mul f.continuous).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_pos (G.pos _ ht x z)]
  apply mul_le_mul_of_nonneg_left _ (G.pos _ ht x z).le
  by_cases hz : f z = 0
  · simp [hz]
  exact (hb z (subset_tsupport _ hz)).trans (le_abs_self _)

theorem test_tendsto (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (L : G.LY A Λ δ)
    (f : C_c(X, ℝ)) (x : X) :
    Tendsto (fun s => ∫ z, G.p s x z * f z ∂G.μ) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨B,hB,q⟩ := test_modulus f x (half_pos he)
  have a : Continuous (fun t => ε/2 + B * (Real.sqrt Λ * t + 2 * Real.sqrt (A*t))) := by fun_prop
  have e := (a.tendsto 0).eventually (gt_mem_nhds (show ε/2 + B * (Real.sqrt Λ * 0 +
    2 * Real.sqrt (A*0)) < ε by simpa using half_lt_self he))
  filter_upwards [self_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds] with s hs i
  obtain ⟨m,j,k⟩ := G.moment hA hΛ hδ L (show 0 < s from hs) x
  have l := G.integrable _ hs x
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ i
  calc
    _ = |∫ z, G.p s x z * f z - G.p s x z * f x ∂G.μ| := by
      rw [integral_sub (G.test_integrable f hs x) (l.mul_const _),integral_mul_const,m,one_mul]
    _ ≤ ∫ z, |G.p s x z * f z - G.p s x z * f x| ∂G.μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, ε/2 * G.p s x z + B * (dist x z * G.p s x z) ∂G.μ := by
      apply integral_mono ((G.test_integrable f hs x).sub (l.mul_const _)).abs
        ((l.const_mul _).add (j.const_mul _))
      intro z
      dsimp only [Pi.sub_apply,Pi.add_apply]
      rw [← mul_sub,abs_mul,abs_of_pos (G.pos _ hs x z)]
      convert mul_le_mul_of_nonneg_left (q z) (G.pos _ hs x z).le using 1
      ring
    _ ≤ _ := by
      rw [integral_add (l.const_mul _) (j.const_mul _),
        integral_const_mul, integral_const_mul, m, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left k hB)

end
end LiYau.GradientKernel
