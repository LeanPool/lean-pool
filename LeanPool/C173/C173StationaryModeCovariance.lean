/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call27ScalarVariation
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Exact stationary covariance of the physical harmonic modes -/

@[expose] public section

open Matrix MeasureTheory

namespace C173

noncomputable section

private theorem harmonic_kernel_product_integral {rate : ℝ} (hRate : rate ≠ 0)
    (s t a b : ℝ) :
    (∫ u in a..b, Call27.sourceKernel rate s u * Call27.sourceKernel rate t u) =
      (Real.exp (-rate * (s + t - 2 * b)) -
        Real.exp (-rate * (s + t - 2 * a))) / (2 * rate) := by
  let primitive := fun u : ℝ ↦ Real.exp (-rate * (s + t - 2 * u)) / (2 * rate)
  have hDeriv (u : ℝ) : HasDerivAt primitive
      (Call27.sourceKernel rate s u * Call27.sourceKernel rate t u) u := by
    have hl := (hasDerivAt_const u (s + t)).sub ((hasDerivAt_id u).const_mul (2 : ℝ))
    have hh := ((hl.const_mul (-rate)).exp).div_const (2 * rate)
    change HasDerivAt primitive _ u at hh
    refine hh.congr_deriv ?_
    change Real.exp (-rate * (s + t - 2 * u)) * (-rate * (0 - 2 * 1)) / (2 * rate) = _
    simp only [Call27.sourceKernel, ← Real.exp_add, mul_one, zero_sub]
    rw [show -rate * (s - u) + -rate * (t - u) = -rate * (s + t - 2 * u) by ring]
    field_simp
  have hcont : Continuous (fun u ↦
      Call27.sourceKernel rate s u * Call27.sourceKernel rate t u) := by
    unfold Call27.sourceKernel
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hDeriv u)
    (hcont.intervalIntegrable a b)
  rw [h]
  exact (sub_div _ _ _).symm

/-- Gibbs initial variance and independent Brownian variance sum to the
exact stationary covariance with the physical noise scale. -/
theorem harmonic_stationary_mode_covariance {rate T s t : ℝ} (hRate : 0 < rate) :
    (T / rate) * Real.exp (-rate * (s + t)) +
      (2 * T) * (∫ u in 0..min s t, Call27.sourceKernel rate s u *
        Call27.sourceKernel rate t u) =
    (T / rate) * Real.exp (-rate * |t - s|) := by
  rw [harmonic_kernel_product_integral hRate.ne']
  have hmin : s + t - 2 * min s t = |t - s| := by
    rcases le_total s t with h | h
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  rw [hmin]
  simp only [mul_zero, sub_zero]
  field_simp
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Applying the inverse of the native positive stiffness to an eigenmode
produces precisely the reciprocal eigenrate. -/
theorem harmonic_inverse_eigenmode (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (v : ι → ℝ) {rate : ℝ} (hr : rate ≠ 0)
    (hv : K *ᵥ v = rate • v) :
    K⁻¹ *ᵥ v = rate⁻¹ • v := by
  have hd : IsUnit K.det := isUnit_iff_ne_zero.2 hK.det_pos.ne'
  have h : K⁻¹ *ᵥ (K *ᵥ v) = v := by
    rw [mulVec_mulVec, K.nonsing_inv_mul hd, one_mulVec]
  rw [hv, mulVec_smul] at h
  calc
    _ = rate⁻¹ • (rate • (K⁻¹ *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    _ = _ := by rw [h]

end
end C173
