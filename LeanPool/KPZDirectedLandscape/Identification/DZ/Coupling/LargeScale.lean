/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Superpolynomial failure probabilities beat the number of cells

For `ℓ = -log r` large, `ℓ¹⁰ r^{1/3} ≤ 1` and `K e^ℓ (e^{-ℓ²} + e^{-δ ℓ^{3/2}}) ≤ e^{-ℓ} = r`
(`exists_large_scale`). This is the bound `C exp(-c log²(r))` in (26) of Dauvergne–Zhang
(arXiv:2412.13032) in the form used here.
-/

public section

open Filter Topology

namespace KPZIdentification.DZ.Coupling

theorem exists_large_scale (K A : ℝ) {δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ ℓ₀ : ℝ, ∀ ℓ, ℓ₀ ≤ ℓ → 300 ≤ ℓ ∧ A ≤ ℓ ∧ ℓ ^ 10 * Real.exp (-(ℓ / 3)) ≤ 1 ∧
      K * Real.exp ℓ * (Real.exp (-ℓ ^ 2) + Real.exp (-δ * ℓ ^ ((3 : ℝ) / 2))) ≤
        Real.exp (-ℓ) := by
  have h1 : Tendsto (fun ℓ : ℝ => ℓ ^ 10 * Real.exp (-(ℓ / 3))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 10).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3))).const_mul (3 ^ 10)
    rw [mul_zero] at h
    refine h.congr fun ℓ => ?_
    simp only [Function.comp_apply, id]
    rw [div_pow]; ring
  obtain ⟨ℓ₁, hℓ₁⟩ := eventually_atTop.mp (h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max 300 (max A (max ℓ₁ (max (Real.log (2 * K)) ((3 / δ) ^ 2)))), fun ℓ hℓ => ?_⟩
  have e300 : 300 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ' := (le_max_right _ _).trans hℓ
  have hℓ'' := (le_max_right _ _).trans hℓ'
  have hℓ''' := (le_max_right _ _).trans hℓ''
  have eK : Real.log (2 * K) ≤ ℓ := (le_max_left _ _).trans hℓ'''
  have eδ : (3 / δ) ^ 2 ≤ ℓ := (le_max_right _ _).trans hℓ'''
  refine ⟨e300, (le_max_left _ _).trans hℓ', hℓ₁ ℓ ((le_max_left _ _).trans hℓ''), ?_⟩
  have h0 : 0 < ℓ := by linarith
  have a1 : Real.exp (-ℓ ^ 2) ≤ Real.exp (-(3 * ℓ)) := Real.exp_le_exp.mpr (by nlinarith)
  have a2 : Real.exp (-δ * ℓ ^ ((3 : ℝ) / 2)) ≤ Real.exp (-(3 * ℓ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsplit : ℓ ^ ((3 : ℝ) / 2) = ℓ * Real.sqrt ℓ := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h0,
        Real.rpow_one]
    have hsq : 3 / δ ≤ Real.sqrt ℓ := Real.le_sqrt_of_sq_le eδ
    rw [div_le_iff₀ hδ] at hsq
    rw [hsplit]
    nlinarith
  have hK2 : 2 * K ≤ Real.exp ℓ := (Real.log_le_iff_le_exp (by positivity)).mp eK
  have e3 : Real.exp ℓ * Real.exp ℓ * Real.exp (-(3 * ℓ)) = Real.exp (-ℓ) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc _ ≤ K * Real.exp ℓ * (Real.exp (-(3 * ℓ)) + Real.exp (-(3 * ℓ))) :=
        mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity)
    _ = 2 * K * (Real.exp ℓ * Real.exp (-(3 * ℓ))) := by ring
    _ ≤ Real.exp ℓ * (Real.exp ℓ * Real.exp (-(3 * ℓ))) :=
        mul_le_mul_of_nonneg_right hK2 (by positivity)
    _ = _ := by rw [← mul_assoc, e3]

end KPZIdentification.DZ.Coupling

end
