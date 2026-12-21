/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the Lean module system and Lean Pool’s Dirichlet nonvanishing statement.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Defs

/-!
# Size and regularity of the difference kernel

`K(s) = (1/(h s)) ∫_x^{x+h} u^s du`, so `‖K(s)‖ ≤ (x+h)^σ / ‖s‖` (good for `|t| ≤ (x+h)/h`), and
directly `‖K(s)‖ ≤ 2 (x+h)^{σ+1} / (h ‖s‖²)` (good for large `|t|`).
-/

@[expose] public noncomputable section

open Complex

namespace ErdosGRH

theorem kernel_eq_integral {x h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    kernel x h s = (1 / ((h : ℂ) * s)) * ∫ u in x..(x + h), (u : ℂ) ^ s := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  rw [integral_cpow (Or.inl (by linarith)), kernel]
  field_simp

theorem norm_kernel_le {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖kernel x h s‖ ≤ (x + h) ^ s.re / ‖s‖ := by
  rw [kernel_eq_integral hh hs]
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hbound : ∀ u ∈ Set.uIoc x (x + h), ‖(u : ℂ) ^ s‖ ≤ (x + h) ^ s.re := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]
    exact Real.rpow_le_rpow (by linarith [hu.1]) hu.2 hs.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have habs : |x + h - x| = h := by rw [add_sub_cancel_left, abs_of_pos hh]
  rw [habs] at hint
  rw [norm_mul]
  have h1 : ‖1 / ((h : ℂ) * s)‖ = 1 / (h * ‖s‖) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  rw [h1]
  calc 1 / (h * ‖s‖) * ‖∫ u in x..(x + h), (u : ℂ) ^ s‖
      ≤ 1 / (h * ‖s‖) * ((x + h) ^ s.re * h) := by gcongr
    _ = (x + h) ^ s.re / ‖s‖ := by field_simp

theorem norm_kernel_le' {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖kernel x h s‖ ≤ 2 * (x + h) ^ (s.re + 1) / (h * ‖s‖ ^ 2) := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hs1 : ‖s‖ ≤ ‖s + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]
    nlinarith
  have hnum : ‖((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)‖ ≤ 2 * (x + h) ^ (s.re + 1) := by
    have e1 : ‖((x + h : ℝ) : ℂ) ^ (s + 1)‖ = (x + h) ^ (s.re + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp
    have e2 : ‖(x : ℂ) ^ (s + 1)‖ = x ^ (s.re + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp
    have e3 : x ^ (s.re + 1) ≤ (x + h) ^ (s.re + 1) :=
      Real.rpow_le_rpow hx.le (by linarith) (by linarith)
    calc _ ≤ ‖((x + h : ℝ) : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ := norm_sub_le _ _
      _ ≤ 2 * (x + h) ^ (s.re + 1) := by rw [e1, e2]; linarith
  have hden : h * ‖s‖ ^ 2 ≤ ‖(h : ℂ) * s * (s + 1)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, sq, ← mul_assoc]
    gcongr
  rw [kernel, norm_div]
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

theorem differentiableAt_kernel {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (kernel x h) s := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hxh : ((x + h : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  unfold kernel
  apply DifferentiableAt.div
  · apply DifferentiableAt.sub
    · exact (differentiableAt_id.add_const 1).const_cpow (Or.inl hxh)
    · exact (differentiableAt_id.add_const 1).const_cpow (Or.inl hx0)
  · fun_prop
  · exact mul_ne_zero (mul_ne_zero hh0 hs0) hs1

end ErdosGRH
