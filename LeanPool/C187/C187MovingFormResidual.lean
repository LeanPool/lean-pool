/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Compare an increasing trap sequence with its simultaneously truncated pair term. -/

@[expose] public section

open Filter
open scoped Topology

namespace C187.PassB

/-- A uniform bilinear difference that vanishes on each fixed trial state
preserves strong convergence of coercive weak solutions under a moving trap. -/
theorem tendsto_weak_solutions_of_moving_form_residual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B C : ℕ → E →L[ℝ] E →L[ℝ] ℝ) (f : E →L[ℝ] ℝ)
    (u v : ℕ → E) (x : E) (hu : Tendsto u atTop (𝓝 x))
    (hBu : ∀ n y, B n (u n) y = f y) (hCv : ∀ n y, C n (v n) y = f y)
    {c K : ℝ} (hc : 0 < c) (hC : ∀ n y, c * ‖y‖ ^ 2 ≤ C n y y)
    (hBound : ∀ n y, ‖(B n - C n) y‖ ≤ K * ‖y‖)
    (hResidual : Tendsto (fun n => ‖(B n - C n) x‖) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 x) := by
  let D (n : ℕ) : E →L[ℝ] E →L[ℝ] ℝ := B n - C n
  have hDiff (n : ℕ) : ‖v n - u n‖ ≤ ‖D n (u n)‖ / c := by
    let e := v n - u n
    by_cases he : e = 0
    · change ‖e‖ ≤ _
      rw [he, norm_zero]
      exact div_nonneg (norm_nonneg _) hc.le
    have hn : 0 < ‖e‖ := norm_pos_iff.mpr he
    have hEq : C n e e = D n (u n) e := by
      change C n (v n - u n) e = (B n - C n) (u n) e
      rw [map_sub (C n) (v n) (u n)]
      change C n (v n) e - C n (u n) e = B n (u n) e - C n (u n) e
      rw [hCv, hBu]
    have h := (hC n e).trans (hEq ▸ (le_abs_self _).trans ((D n (u n)).le_opNorm e))
    rw [pow_two, ← mul_assoc] at h
    have he' := le_of_mul_le_mul_right h hn
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using he')
  have hUpper (n : ℕ) :
      ‖D n (u n)‖ ≤ K * ‖u n - x‖ + ‖D n x‖ := by
    calc
      _ = ‖D n (u n - x) + D n x‖ := by
        rw [map_sub (D n) (u n) x, sub_add_cancel]
      _ ≤ ‖D n (u n - x)‖ + ‖D n x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_left (hBound n (u n - x)) _
  have hconst : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have hsmall : Tendsto (fun n => ‖u n - x‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hu.sub hconst).norm
  have hR : Tendsto (fun n => ‖D n x‖) atTop (𝓝 0) := hResidual
  have hUp : Tendsto (fun n => (K * ‖u n - x‖ + ‖D n x‖) / c) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_div] using ((hsmall.const_mul K).add hR).div_const c
  have hnorm : Tendsto (fun n => ‖v n - u n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp (fun _ => norm_nonneg _)
      (fun n => (hDiff n).trans (div_le_div_of_nonneg_right (hUpper n) hc.le))
  have hz : Tendsto (fun n => v n - u n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa only [Pi.add_apply, sub_add_cancel, zero_add] using hz.add hu

private theorem applied_opNorm_of_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, ‖x‖ ≤ 1 → |L x| ≤ K) : ‖L‖ ≤ K := by
  apply L.opNorm_le_bound hK
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ ≤ 1 := by
    change ‖‖x‖⁻¹ • x‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hxy : x = ‖x‖ • y := by
    change x = ‖x‖ • (‖x‖⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hLy : ‖L y‖ ≤ K := h y hy
  calc
    _ = ‖L (‖x‖ • y)‖ := congrArg (fun u => ‖L u‖) hxy
    _ = K * ‖x‖ - (K - ‖L y‖) * ‖x‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
      ring
    _ ≤ _ := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hLy) (norm_nonneg _))

/-- The moving-form comparison in the native fixed-source and unit-ball form. -/
theorem tendsto_weak_solutions_of_moving_form_unit_residual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B C : ℕ → E →L[ℝ] E →L[ℝ] ℝ) (f : E →L[ℝ] ℝ)
    (u v : ℕ → E) (x : E) (hu : Tendsto u atTop (𝓝 x))
    (hBu : ∀ n y, B n (u n) y = f y) (hCv : ∀ n y, C n (v n) y = f y)
    {c K : ℝ} (hc : 0 < c) (hC : ∀ n y, c * ‖y‖ ^ 2 ≤ C n y y) (hK : 0 ≤ K)
    (hBound : ∀ n y z, ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → |(B n - C n) y z| ≤ K)
    (hRes : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ y, ‖y‖ ≤ 1 → |(B n - C n) x y| ≤ ε) :
    Tendsto v atTop (𝓝 x) := by
  have hOp (n : ℕ) (y : E) : ‖(B n - C n) y‖ ≤ K * ‖y‖ := by
    let D := B n - C n
    by_cases hy : y = 0
    · simp [hy]
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let z := ‖y‖⁻¹ • y
    have hz : ‖z‖ ≤ 1 := by
      change ‖‖y‖⁻¹ • y‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    have hyz : y = ‖y‖ • z := by
      change y = ‖y‖ • (‖y‖⁻¹ • y)
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hDz := applied_opNorm_of_unit (D z) hK (fun w hw => hBound n z w hz hw)
    change ‖D y‖ ≤ _
    calc
      _ = ‖D (‖y‖ • z)‖ := congrArg (fun y => ‖D y‖) hyz
      _ = ‖y‖ * ‖D z‖ := by rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg y)]
      _ ≤ K * ‖y‖ := by
        rw [mul_comm K ‖y‖]
        exact mul_le_mul_of_nonneg_left hDz (norm_nonneg _)
  have hr : Tendsto (fun n => ‖(B n - C n) x‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hRes (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (applied_opNorm_of_unit ((B n - C n) x) (half_pos hε).le hn).trans_lt (half_lt_self hε)
  exact tendsto_weak_solutions_of_moving_form_residual B C f u v x hu hBu hCv hc hC hOp hr

end C187.PassB
