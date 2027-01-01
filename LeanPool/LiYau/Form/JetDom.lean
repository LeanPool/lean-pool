/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.DerivativeDom

/-! # All kernel time derivatives are dominated by slightly later heat kernels -/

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

omit m [CompleteSpace X] [μ.IsOpenPosMeasure] [SigmaFinite μ] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] in
theorem derivative_product (k : ℕ) (hs : 0 < s) (ht : 0 < t) (x y : X) :
    iteratedDeriv (k+1) (fun u => p u x y) (s+t) =
      ∫ z, iteratedDeriv k (fun u => p u x z) s *
        iteratedDeriv 1 (fun u => p u y z) t ∂μ := by
  have E := h.operator_symm (K.rowD_operator k hs x) (K.rowD_operator 0 ht y)
  rw [rowD_zero,inner_neg_left,inner_neg_right,neg_inj] at E
  rw [K.point_formula _ ht (lt_add_of_pos_left _ hs),add_sub_cancel_right,E,
    ← K.j_formRow k hs,← K.j_formRow (0+1) ht,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K.point_version k hs x,K.point_version 1 ht y] with z hz hy
  rw [hz,hy]
  simp [RCLike.inner_apply,mul_comm]

theorem jet_dom (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (k : ℕ) (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≥ a, ∀ x y, |iteratedDeriv k (fun u => p u x y) t| ≤ B * p (t+ε) x y := by
  induction k generalizing a ε with
  | zero =>
    refine ⟨((a+ε)/a)^(A/δ) * Real.exp (Λ*ε/δ),by positivity,?_⟩
    intro t ht x y
    have pt := ha.trans_le ht
    have E := K.harnack_row h d m hδ L pt (lt_add_of_pos_right _ he) x x y
    simp only [add_sub_cancel_left,dist_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,
      add_zero] at E
    rw [iteratedDeriv_zero,abs_of_pos (K.pos _ pt x y),mul_comm _ (p _ _ _),← mul_assoc]
    refine E.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) (K.pos _ (add_pos pt he) x y).le)
        (Real.exp_pos _).le)
    rw [add_div,add_div,div_self pt.ne',div_self ha.ne']
    exact add_le_add le_rfl (div_le_div_of_nonneg_left he.le ha ht)
  | succ k ih =>
    obtain ⟨B,hB,H⟩ := ih (half_pos ha) (half_pos he)
    obtain ⟨C,hC,J⟩ := K.derivative_dom h d m hA hΛ hδ L (half_pos ha)
      (lt_add_of_pos_right _ (half_pos he))
    refine ⟨B*C,mul_pos hB hC,?_⟩
    intro t ht x y
    let s := t-a/2
    have i : a/2 ≤ s := by unfold s; linarith
    have ps := (half_pos ha).trans_le i
    have u := add_pos ps (half_pos he)
    have v := add_pos (half_pos ha) (half_pos he)
    have I : Integrable (fun z => p (s+ε/2) x z * p (a/2+ε/2) z y) μ :=
      Integrable.of_integral_ne_zero ((K.ck _ u _ v x y).symm.trans_ne
        (K.pos _ (add_pos u v) x y).ne')
    rw [show t = s+a/2 from (sub_add_cancel _ _).symm,K.derivative_product h k ps (half_pos ha),
      show s+a/2+ε = s+ε/2+(a/2+ε/2) by ring,K.ck _ u _ v,← integral_const_mul,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (I.const_mul _)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul,K.symm _ v z y,mul_mul_mul_comm]
    exact mul_le_mul (H s i x z) (J y z) (abs_nonneg _) (mul_nonneg hB.le (K.pos _ u _ _).le)
end Kernel
end
end LiYau.FormData.IsDirichlet
