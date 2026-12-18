/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia, Vlado Vojdanovski
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified to handle arbitrary real frequencies and the displaced simple pole.
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Primitive
public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.MainTerm

/-!
# The translated pole in Perron's formula

Fubini separates the integral over the positive half-ray from the usual
Perron kernel, as in the untwisted case. The new factor has modulus one.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist
open ErdosGRH

theorem shifted_sub_one_mul_ne_zero {z : ℂ} (hz : z.re = 0) {σ t : ℝ} (hσ : 1 < σ) :
    ((σ : ℂ) + t * I - z - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1) ≠ 0 := by
  rw [mul_assoc]
  refine mul_ne_zero ?_ (mul_add_one_ne_zero (by linarith))
  exact ne_zero_of_re_pos (by simp [hz]; linarith)

/-- The pole-term integrand is integrable on `re s = σ > 1`. -/
theorem integrable_shifted_main_term {z : ℂ} (hz : z.re = 0) {y σ : ℝ} (hy : 0 < y) (hσ : 2 ≤ σ) :
    Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
      (((σ : ℂ) + t * I - z - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
  have hσ0 : 0 < σ := by linarith
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  refine ((integrable_inv_norm_mul hσ0).const_mul (y ^ (σ + 1))).mono' ?_ ?_
  · exact ((by fun_prop : Continuous fun t : ℝ ↦ (σ : ℂ) + t * I + 1).const_cpow
      (Or.inl hy0)).div (by fun_prop) (fun t ↦ shifted_sub_one_mul_ne_zero hz (by linarith))
      |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ↦ ?_)
    rw [norm_div, norm_cpow_line hy, mul_assoc, norm_mul]
    have h1 : 1 ≤ ‖(σ : ℂ) + t * I - z - 1‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, hz, sub_zero, one_re]
      exact (show 1 ≤ σ - 1 by linarith).trans (le_abs_self _)
    have hpos : 0 < ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ :=
      norm_pos_iff.2 (mul_add_one_ne_zero hσ0)
    have hy1 : 0 < y ^ (σ + 1) := by positivity
    calc y ^ (σ + 1) / (‖(σ : ℂ) + t * I - z - 1‖ * ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖)
        ≤ y ^ (σ + 1) / (1 * ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by
          gcongr
      _ = y ^ (σ + 1) * (1 / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by ring

theorem shifted_main_term_integral_of_one_lt {z : ℂ} (hz : z.re = 0) {y σ : ℝ} (hy : 1 ≤ y) (hσ :
    1 < σ) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
        (((σ : ℂ) + t * I - z - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) =
      polePrimitive y z := by
  have hσ0 : 0 < σ := by linarith
  have hy0 : 0 < y := by linarith
  set H : ℝ → ℝ → ℂ := fun t u ↦ (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (u : ℂ) ^
    (-((σ : ℂ) + t * I - z)) /
    (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) with hH
  -- step 1: the pole factor as an integral
  have hstep1 : ∀ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
      (((σ : ℂ) + t * I - z - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) =
      ∫ u : ℝ in Set.Ioi 1, H t u := by
    intro t
    have hre : 1 < ((σ : ℂ) + t * I - z).re := by simpa [hz] using hσ
    have h1 := one_div_sub_one_eq_integral hre
    have hfun : (fun u : ℝ ↦ H t u) = fun u : ℝ ↦ ((y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) * (u : ℂ) ^ (-((σ : ℂ) + t * I - z)) := by
      ext u
      simp only [H]
      ring
    rw [hfun, integral_const_mul, ← h1]
    have hne := shifted_sub_one_mul_ne_zero hz (t := t) hσ
    have hne1 : (σ : ℂ) + t * I - z - 1 ≠ 0 := by
      intro h; apply hne; rw [h]; ring
    have hne2 := mul_add_one_ne_zero (t := t) hσ0
    field_simp
  -- step 2: Fubini
  have hmeas : Measurable (Function.uncurry H) := by
    simp only [H, Function.uncurry_def]
    fun_prop
  have hint : Integrable (Function.uncurry H) (volume.prod (volume.restrict (Set.Ioi 1))) := by
    have hg := (integrable_inv_norm_mul hσ0).const_mul (y ^ (σ + 1))
    have hu : IntegrableOn (fun u : ℝ ↦ u ^ (-σ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine (hg.mul_prod hu).mono' hmeas.aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae]
    · refine Filter.Eventually.of_forall (fun t ↦ ?_)
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun u hu ↦ ?_))
      have hu0 : 0 < u := lt_trans one_pos hu
      simp only [Function.uncurry_apply_pair, H]
      rw [norm_div, norm_mul, norm_cpow_line hy0, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      simp only [neg_re, sub_re, hz, sub_zero, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one,
        sub_self, add_zero]
      ring_nf
      exact le_rfl
    · exact (measurableSet_le (by fun_prop) (by fun_prop))
  have hswap := integral_integral_swap hint
  -- step 3: the inner integral is the Perron kernel
  have hinner : ∀ u ∈ Set.Ioi (1 : ℝ), ∫ t : ℝ, H t u =
      ((2 * Real.pi : ℝ) : ℂ) * (((max (y - u) 0 : ℝ) : ℂ) * (u : ℂ) ^ z) := by
    intro u hu
    have hu0 : 0 < u := lt_trans one_pos hu
    have hG := perron_kernel_scaled hy0 hu0 hσ0
    rw [← hG, Complex.real_smul, ← mul_assoc, ← mul_assoc, ← ofReal_mul]
    have hpi : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by field_simp
    rw [hpi, ofReal_one, one_mul, ← integral_mul_const]
    congr 1
    ext t
    simp only [H]
    rw [show -((σ : ℂ) + t * I - z) = -((σ : ℂ) + t * I) + z by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hu0.ne')]
    ring
  calc (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
        (((σ : ℂ) + t * I - z - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))
      = (1 / (2 * Real.pi)) • ∫ t : ℝ, ∫ u : ℝ in Set.Ioi 1, H t u := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hstep1)]
    _ = (1 / (2 * Real.pi)) • ∫ u : ℝ in Set.Ioi 1, ∫ t : ℝ, H t u := by rw [hswap]
    _ = (1 / (2 * Real.pi)) • ∫ u : ℝ in Set.Ioi 1,
          ((2 * Real.pi : ℝ) : ℂ) * (((max (y - u) 0 : ℝ) : ℂ) * (u : ℂ) ^ z) := by
        rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    _ = polePrimitive y z := by
        rw [integral_const_mul, polePrimitive_eq_integral hy hz, Complex.real_smul,
          ← mul_assoc, ← ofReal_mul, one_div, inv_mul_cancel₀ (by positivity), ofReal_one, one_mul]

theorem shifted_main_term_integral {z : ℂ} (hz : z.re = 0) {y : ℝ} (hy : 1 ≤ y) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((2 : ℂ) + t * I + 1) /
        (((2 : ℂ) + t * I - z - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) =
      polePrimitive y z := by
  have h := shifted_main_term_integral_of_one_lt hz hy (σ := 2) one_lt_two
  simpa using h

/-- The translated pole gives the kernel evaluated at the new pole, up to a constant. -/
theorem shifted_main_term_kernel {z : ℂ} (hz : z.re = 0) {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, kernel x h (2 + t * I) / ((2 : ℂ) + t * I - z - 1) =
      kernel x h (z + 1) - 1 / (z + 1) := by
  have hint : ∀ {y : ℝ}, 0 < y → Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((2 : ℂ) + t * I + 1) /
      (((2 : ℂ) + t * I - z - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) := by
    intro y hy
    have h := integrable_shifted_main_term hz hy (σ := 2) le_rfl
    simpa using h
  have hxh : 1 ≤ x + h := by linarith
  have hpt : ∀ t : ℝ, kernel x h (2 + t * I) / ((2 : ℂ) + t * I - z - 1) =
      (1 / (h : ℂ)) * ((((x + h : ℝ) : ℂ) ^ ((2 : ℂ) + t * I + 1) /
        (((2 : ℂ) + t * I - z - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) -
        ((x : ℂ) ^ ((2 : ℂ) + t * I + 1) /
        (((2 : ℂ) + t * I - z - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))) := by
    intro t
    have hne : ((2 : ℂ) + t * I - z - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1) ≠ 0 := by
      have h := shifted_sub_one_mul_ne_zero hz (σ := 2) (t := t) one_lt_two
      simpa using h
    have hne1 : (2 : ℂ) + t * I - z - 1 ≠ 0 := by
      intro h0; apply hne; rw [h0]; ring
    have hne2 : (2 : ℂ) + t * I ≠ 0 := by
      intro h0; apply hne; rw [h0]; ring
    have hne3 : (2 : ℂ) + t * I + 1 ≠ 0 := by
      intro h0; apply hne; rw [h0]; ring
    have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
    rw [kernel]
    field_simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_sub (hint (by linarith)) (hint (by linarith)), ← mul_smul_comm, smul_sub,
    shifted_main_term_integral hz hxh, shifted_main_term_integral hz hx]
  exact polePrimitive_diff hz x h hh

end Chowla.PrimeTwist
