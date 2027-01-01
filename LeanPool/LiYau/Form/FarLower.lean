/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.SliceMoment

/-! # A positive Gaussian minorant for the heat evolution of a ball -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
include K m

open Real

theorem far_lower (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (z : X) {l T : ℝ} (hl : 0 < l) (hT : 0 < T) :
    ∃ κ B : ℝ, 0 < κ ∧ 0 < B ∧ ∀ t ∈ Icc l T, ∀ x : X,
      B * exp (-κ * dist x z ^ 2) ≤ ∫ y in ball z 1, p t y x ∂μ := by
  let r := l/2
  have hr : 0 < r := half_pos hl
  let κ := δ/(4*r)
  let N := (T/r)^(A/δ) * exp (Λ*T/δ)
  have hn : 0 < N := by unfold N; positivity
  let J := ∫ y in ball z 1, p r z y ∂μ
  have hj : 0 < J := by
    apply (integral_pos_iff_support_of_nonneg (fun y => (K.pos _ hr z y).le)
      (K.integrable hr z).integrableOn).mpr
    rw [show Function.support (p r z) = univ from eq_univ_of_forall fun y =>
      (K.pos _ hr z y).ne',Measure.restrict_apply_univ]
    exact measure_ball_pos μ z one_pos
  refine ⟨κ,J/N,by unfold κ; positivity,div_pos hj hn,?_⟩
  intro t ht x
  have q : r ≤ t-r := by unfold r; linarith [ht.1]
  have i : r < t := by linarith
  have pt := hr.trans i
  have H (y : X) : p r z y ≤ p t x y * (N * exp (κ * dist x z ^ 2)) := by
    have e := K.harnack_row h d m hδ L hr i z x y
    rw [dist_comm z x,mul_assoc] at e
    apply e.trans
    apply mul_le_mul_of_nonneg_left _ (K.pos _ pt x y).le
    unfold N
    rw [mul_assoc,← exp_add]
    refine mul_le_mul (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ht.2 hr.le)
      (by positivity)) (exp_le_exp.mpr (add_le_add ?_ ?_)) (exp_pos _).le (by positivity)
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((sub_le_self t hr.le).trans ht.2) hΛ) hδ.le
    · unfold κ
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left q (by norm_num))
  simp_rw [K.symm t pt _ x]
  have e : J ≤ (∫ y in ball z 1, p t x y ∂μ) * (N * exp (κ * dist x z ^ 2)) := by
    rw [← integral_mul_const]
    exact integral_mono (K.integrable hr z).integrableOn
      ((K.integrable pt x).integrableOn.mul_const _) H
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_div,div_le_iff₀ (by positivity)]
  exact e
end Kernel
end
end LiYau.FormData.IsDirichlet
