/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11WeakWindowModes
public import LeanPool.C187.C187NativeProjectedHeatGap

/-! The shifted Hilbert-state windows tend to the original reduced weak state. -/

@[expose] public section

open Filter InnerProductSpace
open scoped InnerProductSpace NNReal Topology

namespace C187.PassB

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem heat_at_zero_of_kernel_orthogonal
    (R : H →L[ℝ] H) (hc : IsCompactOperator R) (hp : R.IsPositive) (s : ℝ)
    (u : H) (hK : ∀ v : H, R v = 0 → ⟪u,v⟫_ℝ = 0) :
    compactResolventHeat R hc hp.isSymmetric s 0 u = u := by
  apply eq_of_inner_resolvent_modes R hc hp.isSymmetric
  intro r v hv
  have hSym : ⟪compactResolventHeat R hc hp.isSymmetric s 0 u,v⟫_ℝ =
      ⟪u,compactResolventHeat R hc hp.isSymmetric s 0 v⟫_ℝ :=
    compactResolventHeat_isSymmetric R hc hp.isSymmetric s 0 u v
  rw [hSym]
  by_cases hr : 0 < r
  · rw [compactResolventHeat_apply_positive_eigenvector R hc hp.isSymmetric s 0 hr hv]
    simp only [NNReal.coe_zero, zero_mul, neg_zero, Real.exp_zero, one_smul]
  · have hEv : compactResolventHeat R hc hp.isSymmetric s 0 v = 0 := by
      simpa only [resolventHeatWeight, hr, ite_false, zero_smul] using
        compactResolventHeat_apply_eigenvector R hc hp.isSymmetric s 0 hv
    rw [hEv, inner_zero_right]
    by_cases hzero : r = 0
    · exact (hK v (by simpa only [hzero, zero_smul] using hv)).symm
    · have hr' : r < 0 := lt_of_le_of_ne (le_of_not_gt hr) hzero
      have hnn := hp.inner_nonneg_left v
      rw [hv, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnn
      have hz : ‖v‖ = 0 := by
        by_contra hn
        exact (not_lt_of_ge hnn) (mul_neg_of_neg_of_pos hr' (sq_pos_of_ne_zero hn))
      rw [norm_eq_zero.mp hz, inner_zero_right]

theorem tendsto_shifted_heat_left_right
    (R : H →L[ℝ] H) (hc : IsCompactOperator R) (hp : R.IsPositive)
    (s E Δ : ℝ) (hΔ : 0 < Δ) (u : H)
    (hK : ∀ v : H, R v = 0 → ⟪u,v⟫_ℝ = 0)
    (hGap : ∀ t : ℝ≥0, ‖compactResolventHeat R hc hp.isSymmetric s t u‖ ≤
      Real.exp (-((t : ℝ)*(E+Δ))) * ‖u‖) :
    (Tendsto (fun t : ℝ => Real.exp (t*E) •
      compactResolventHeat R hc hp.isSymmetric s t.toNNReal u) (𝓝 0) (𝓝 u)) ∧
    (Tendsto (fun t : ℝ => Real.exp (t*E) •
      compactResolventHeat R hc hp.isSymmetric s t.toNNReal u) atTop (𝓝 0)) := by
  let S := compactResolventHeat R hc hp.isSymmetric s
  let V (t : ℝ) := Real.exp (t*E) • S t.toNNReal u
  have hC : Continuous V := (Real.continuous_exp.comp (continuous_id.mul continuous_const)).smul
    ((continuous_compactResolventHeat_apply R hc hp.isSymmetric s u).comp continuous_real_toNNReal)
  have h0 : V 0 = u := by
    simp only [V, zero_mul, Real.exp_zero, one_smul, Real.toNNReal_zero, S]
    exact heat_at_zero_of_kernel_orthogonal R hc hp s u hK
  have hAt0 : Tendsto V (𝓝 0) (𝓝 u) := by
    rw [← h0]
    exact hC.continuousAt.tendsto
  refine ⟨hAt0, ?_⟩
  change Tendsto V atTop (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hLin : Tendsto (fun t : ℝ => (-Δ)*t) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hΔ) tendsto_id
  have hExp := (Real.tendsto_exp_atBot.comp hLin).mul_const ‖u‖
  simp only [Function.comp_def, zero_mul] at hExp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExp
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h := hGap t.toNNReal
  rw [Real.coe_toNNReal _ ht] at h
  calc
    ‖V t‖ = Real.exp (t*E) * ‖S t.toNNReal u‖ := by
      dsimp [V]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (t*E) * (Real.exp (-(t*(E+Δ))) * ‖u‖) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = Real.exp ((-Δ)*t) * ‖u‖ := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

end C187.PassB
