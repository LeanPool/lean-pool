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

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Perron

/-!
# The pole term, computed on `re s = 2` (no residue theorem)

`1/(s-1) = ∫₁^∞ u^{-s} du` for `re s > 1`, so by Fubini and `perron_kernel_scaled`,
`(1/2π) ∫ y^{s+1} / ((s-1)s(s+1)) dt = ∫₁^∞ (y-u)₊ du = (y-1)²/2` for `y ≥ 1`.
Differencing gives the main term `x - 1 + h/2`. Only the holomorphic part `-logDeriv E · K` is
moved to the left, so the contour shift crosses no pole.
-/

@[expose] public noncomputable section

open Complex MeasureTheory

namespace ErdosGRH

theorem one_div_sub_one_eq_integral {s : ℂ} (hs : 1 < s.re) :
    1 / (s - 1) = ∫ u : ℝ in Set.Ioi 1, (u : ℂ) ^ (-s) := by
  have h_exp : (-s).re < -1 := by simpa using hs
  rw [integral_Ioi_cpow_of_lt h_exp one_pos, ofReal_one, one_cpow]
  have hs1 : s - 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hs2 : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  field_simp
  ring

/-- `∫₁^∞ (y - u)₊ du = (y - 1)²/2`. -/
theorem integral_Ioi_max_sub {y : ℝ} (hy : 1 ≤ y) :
    ∫ u : ℝ in Set.Ioi 1, max (y - u) 0 = (y - 1) ^ 2 / 2 := by
  have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc 1 y ∪ Set.Ioi y := (Set.Ioc_union_Ioi_eq_Ioi hy).symm
  have hcont : Continuous (fun u : ℝ ↦ max (y - u) 0) := by fun_prop
  have hint1 : IntegrableOn (fun u : ℝ ↦ max (y - u) 0) (Set.Ioc 1 y) :=
    (hcont.integrableOn_Icc (a := 1) (b := y)).mono_set Set.Ioc_subset_Icc_self
  have hzero : ∀ u ∈ Set.Ioi y, max (y - u) 0 = 0 := fun u hu ↦
    max_eq_right (by linarith [Set.mem_Ioi.1 hu])
  have hint2 : IntegrableOn (fun u : ℝ ↦ max (y - u) 0) (Set.Ioi y) :=
    (integrableOn_zero).congr_fun (fun u hu ↦ (hzero u hu).symm) measurableSet_Ioi
  rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi hint1 hint2,
    setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, add_zero,
    ← intervalIntegral.integral_of_le hy]
  have hcongr : ∫ u in (1 : ℝ)..y, max (y - u) 0 = ∫ u in (1 : ℝ)..y, (y - u) := by
    refine intervalIntegral.integral_congr (fun u hu ↦ ?_)
    rw [Set.uIcc_of_le hy] at hu
    exact max_eq_left (by linarith [hu.2])
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  simp
  ring

theorem norm_sub_one_ge {σ t : ℝ} (hσ : 2 ≤ σ) : 1 ≤ ‖(σ : ℂ) + t * I - 1‖ := by
  calc (1 : ℝ) ≤ |((σ : ℂ) + t * I - 1).re| := by
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, one_re]
        rw [abs_of_pos (by linarith)]
        linarith
    _ ≤ ‖(σ : ℂ) + t * I - 1‖ := Complex.abs_re_le_norm _

theorem sub_one_mul_ne_zero {σ t : ℝ} (hσ : 1 < σ) :
    ((σ : ℂ) + t * I - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1) ≠ 0 := by
  rw [mul_assoc]
  refine mul_ne_zero ?_ (mul_add_one_ne_zero (by linarith))
  exact ne_zero_of_re_pos (by simp; linarith)

/-- The pole-term integrand is integrable on `re s = σ > 1`. -/
theorem integrable_main_term {y σ : ℝ} (hy : 0 < y) (hσ : 2 ≤ σ) :
    Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
      (((σ : ℂ) + t * I - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
  have hσ0 : 0 < σ := by linarith
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  refine ((integrable_inv_norm_mul hσ0).const_mul (y ^ (σ + 1))).mono' ?_ ?_
  · exact ((by fun_prop : Continuous fun t : ℝ ↦ (σ : ℂ) + t * I + 1).const_cpow
      (Or.inl hy0)).div (by fun_prop) (fun t ↦ sub_one_mul_ne_zero (by linarith))
      |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ↦ ?_)
    rw [norm_div, norm_cpow_line hy, mul_assoc, norm_mul]
    have h1 := norm_sub_one_ge (t := t) hσ
    have hpos : 0 < ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ :=
      norm_pos_iff.2 (mul_add_one_ne_zero hσ0)
    have hy1 : 0 < y ^ (σ + 1) := by positivity
    calc y ^ (σ + 1) / (‖(σ : ℂ) + t * I - 1‖ * ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖)
        ≤ y ^ (σ + 1) / (1 * ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by
          gcongr
      _ = y ^ (σ + 1) * (1 / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by ring

theorem main_term_integral_of_one_lt {y σ : ℝ} (hy : 1 ≤ y) (hσ : 1 < σ) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
        (((σ : ℂ) + t * I - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) =
      (((y - 1) ^ 2 / 2 : ℝ) : ℂ) := by
  have hσ0 : 0 < σ := by linarith
  have hy0 : 0 < y := by linarith
  set H : ℝ → ℝ → ℂ := fun t u ↦ (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (u : ℂ) ^ (-((σ : ℂ) + t * I)) /
    (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) with hH
  -- step 1: the pole factor as an integral
  have hstep1 : ∀ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
      (((σ : ℂ) + t * I - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) =
      ∫ u : ℝ in Set.Ioi 1, H t u := by
    intro t
    have hre : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
    have h1 := one_div_sub_one_eq_integral hre
    have hfun : (fun u : ℝ ↦ H t u) = fun u : ℝ ↦ ((y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) * (u : ℂ) ^ (-((σ : ℂ) + t * I)) := by
      ext u
      simp only [H]
      ring
    rw [hfun, integral_const_mul, ← h1]
    have hne := sub_one_mul_ne_zero (t := t) hσ
    have hne1 : (σ : ℂ) + t * I - 1 ≠ 0 := by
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
      simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      ring_nf
      exact le_rfl
    · exact (measurableSet_le (by fun_prop) (by fun_prop))
  have hswap := integral_integral_swap hint
  -- step 3: the inner integral is the Perron kernel
  have hinner : ∀ u ∈ Set.Ioi (1 : ℝ), ∫ t : ℝ, H t u =
      ((2 * Real.pi : ℝ) : ℂ) * ((max (y - u) 0 : ℝ) : ℂ) := by
    intro u hu
    have hu0 : 0 < u := lt_trans one_pos hu
    have hG := perron_kernel_scaled hy0 hu0 hσ0
    rw [← hG, Complex.real_smul, ← mul_assoc, ← ofReal_mul]
    have hpi : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by field_simp
    rw [hpi, ofReal_one, one_mul]
  calc (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
        (((σ : ℂ) + t * I - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))
      = (1 / (2 * Real.pi)) • ∫ t : ℝ, ∫ u : ℝ in Set.Ioi 1, H t u := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hstep1)]
    _ = (1 / (2 * Real.pi)) • ∫ u : ℝ in Set.Ioi 1, ∫ t : ℝ, H t u := by rw [hswap]
    _ = (1 / (2 * Real.pi)) • ∫ u : ℝ in Set.Ioi 1,
          ((2 * Real.pi : ℝ) : ℂ) * ((max (y - u) 0 : ℝ) : ℂ) := by
        rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    _ = (((y - 1) ^ 2 / 2 : ℝ) : ℂ) := by
        rw [integral_const_mul, integral_complex_ofReal, integral_Ioi_max_sub hy, Complex.real_smul,
          ← mul_assoc, ← ofReal_mul, ← ofReal_mul]
        congr 1
        field_simp

theorem main_term_integral {y : ℝ} (hy : 1 ≤ y) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((2 : ℂ) + t * I + 1) /
        (((2 : ℂ) + t * I - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) =
      (((y - 1) ^ 2 / 2 : ℝ) : ℂ) := by
  have h := main_term_integral_of_one_lt hy (σ := 2) one_lt_two
  simpa using h

/-- `(1/h)((x+h-1)²/2 - (x-1)²/2) = x - 1 + h/2`. -/
theorem main_term_kernel {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, kernel x h (2 + t * I) / ((2 : ℂ) + t * I - 1) =
      ((x - 1 + h / 2 : ℝ) : ℂ) := by
  have hint : ∀ {y : ℝ}, 0 < y → Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((2 : ℂ) + t * I + 1) /
      (((2 : ℂ) + t * I - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) := by
    intro y hy
    have h := integrable_main_term hy (σ := 2) le_rfl
    simpa using h
  have hxh : 1 ≤ x + h := by linarith
  have hpt : ∀ t : ℝ, kernel x h (2 + t * I) / ((2 : ℂ) + t * I - 1) =
      (1 / (h : ℂ)) * ((((x + h : ℝ) : ℂ) ^ ((2 : ℂ) + t * I + 1) /
        (((2 : ℂ) + t * I - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) -
        ((x : ℂ) ^ ((2 : ℂ) + t * I + 1) /
        (((2 : ℂ) + t * I - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))) := by
    intro t
    have hne : ((2 : ℂ) + t * I - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1) ≠ 0 := by
      have h := sub_one_mul_ne_zero (σ := 2) (t := t) one_lt_two
      simpa using h
    have hne1 : (2 : ℂ) + t * I - 1 ≠ 0 := by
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
    main_term_integral hxh, main_term_integral hx]
  have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  push_cast
  field_simp
  ring

end ErdosGRH
