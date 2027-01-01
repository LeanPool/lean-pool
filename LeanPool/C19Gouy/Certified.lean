/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy.Observation
public import LeanPool.C19Gouy.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Analytic tail and detector angle certificates -/

@[expose] public section

namespace Gouy

open Complex MeasureTheory Set

noncomputable section

/-- Product Gaussian density at a general positive inverse variance. -/
def gaussianDensity (b : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  ∏ i, Real.exp (-b * k i ^ 2)

theorem density_eq_exp (b : ℝ) (k : Fin 3 → ℝ) :
    gaussianDensity b k = Real.exp (-b * ∑ i, k i ^ 2) := by
  unfold gaussianDensity
  rw [← Real.exp_sum, Finset.mul_sum]

theorem density_integrable {b : ℝ} (hb : 0 < b) : Integrable (gaussianDensity b) :=
  Integrable.fintype_prod (f := fun (_ : Fin 3) x => Real.exp (-b * x ^ 2))
    (μ := fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ => integrable_exp_neg_mul_sq hb)

theorem density_mass (b : ℝ) :
    (∫ k : Fin 3 → ℝ, gaussianDensity b k) = Real.sqrt (Real.pi / b) ^ 3 := by
  unfold gaussianDensity
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin 3) (x : ℝ) =>
    Real.exp (-b * x ^ 2))]
  simp only [Fin.prod_univ_three, integral_gaussian]
  ring

theorem envelopeMass_eq : envelopeMass = Real.sqrt Real.pi ^ 3 := by
  have he (k : Fin 3 → ℝ) : gaussianEnvelope k = gaussianDensity 1 k := by
    rw [density_eq_exp, gaussianEnvelope, neg_one_mul]
  simpa [envelopeMass, he] using density_mass 1

theorem envelopeMass_pos : 0 < envelopeMass := by
  rw [envelopeMass_eq]
  positivity

private theorem half_density_mass :
    (∫ k : Fin 3 → ℝ, gaussianDensity (1 / 2) k) ≤ 3 * envelopeMass := by
  rw [density_mass, envelopeMass_eq, show Real.pi / (1 / 2) = 2 * Real.pi by ring,
    Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_pow]
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hb : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs]
    _ ≤ 3 := by linarith

private theorem norm_sq_outside {R : ℝ} (hR : 0 ≤ R) {k : Fin 3 → ℝ}
    (hk : k ∉ retainedBand R) : R ^ 2 ≤ ∑ i, k i ^ 2 := by
  have hb : ∃ i : Fin 3, R < |k i| := by
    by_contra! h
    apply hk
    intro i _
    exact abs_le.mp (h i)
  obtain ⟨i, hi⟩ := hb
  have hsq : R ^ 2 ≤ k i ^ 2 := by
    calc
      R ^ 2 ≤ |k i| ^ 2 := pow_le_pow_left₀ hR hi.le 2
      _ = k i ^ 2 := sq_abs _
  exact hsq.trans (Finset.single_le_sum (f := fun j : Fin 3 => k j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- The omitted mass is bounded relative to the complete Gaussian mass. -/
theorem gaussian_relative_tail {R : ℝ} (hR : 0 ≤ R) :
    gaussianTail R ≤ (3 * Real.exp (-(R ^ 2) / 2)) * envelopeMass := by
  let tail : Set (Fin 3 → ℝ) := (retainedBand R)ᶜ
  let c := Real.exp (-(R ^ 2) / 2)
  have hh := (density_integrable (b := 1 / 2) (by norm_num)).const_mul c
  have hmono : (∫ k in tail, gaussianEnvelope k) ≤
      ∫ k in tail, c * gaussianDensity (1 / 2) k := by
    apply setIntegral_mono_on envelope_integrable.integrableOn hh.integrableOn
      (measurable_retainedBand _).compl
    intro k hk
    rw [gaussianEnvelope, density_eq_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hs := norm_sq_outside hR hk
    change -(∑ i, k i ^ 2) ≤ -(R ^ 2) / 2 + -(1 / 2) * ∑ i, k i ^ 2
    linarith
  have hfull := setIntegral_le_integral (s := tail) hh
    (ae_of_all _ (fun k => by unfold gaussianDensity; positivity))
  calc
    gaussianTail R ≤ ∫ k in tail, c * gaussianDensity (1 / 2) k := hmono
    _ ≤ ∫ k : Fin 3 → ℝ, c * gaussianDensity (1 / 2) k := hfull
    _ ≤ (3 * c) * envelopeMass := by
      rw [integral_const_mul]
      calc
        _ ≤ c * (3 * envelopeMass) :=
          mul_le_mul_of_nonneg_left half_density_mass (Real.exp_pos _).le
        _ = _ := by ring

theorem radius_eight_tail : gaussianTail 8 ≤ envelopeMass / 1000000 := by
  have he : (2 : ℝ) ^ 32 ≤ Real.exp 32 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 32
    rwa [← Real.exp_natCast_mul, mul_one] at h
  have hsmall : 3 * Real.exp (-(8 : ℝ) ^ 2 / 2) ≤ 1 / 1000000 := by
    norm_num [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith
  exact (gaussian_relative_tail (R := 8) (by norm_num)).trans
    (by simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_right hsmall envelopeMass_pos.le)

/-- Squaring the normalized Gaussian removes the principal square root. -/
theorem gaussianRatio_sq (t : ℝ) : gaussianRatio t ^ 2 = (1 + I * (t : ℂ))⁻¹ := by
  have root_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [one_div]
    exact Complex.cpow_nat_inv_pow z (n := 2) (by decide)
  rw [gaussianRatio, div_pow, gaussianReadout_eq, gaussianReadout_eq, root_sq, root_sq]
  simp only [ofReal_zero, mul_zero, add_zero, div_one]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = ((Real.pi : ℂ) * (Real.pi : ℂ)⁻¹) * (1 + I * (t : ℂ))⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]

theorem gaussianRatio_norm_le (t : ℝ) : ‖gaussianRatio t‖ ≤ 1 := by
  have hnorm : 1 ≤ ‖(1 + I * (t : ℂ) : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (1 + I * (t : ℂ))
    simpa [Complex.mul_re] using h
  have hs := congrArg norm (gaussianRatio_sq t)
  rw [norm_pow, norm_inv] at hs
  have hinv : ‖(1 + I * (t : ℂ) : ℂ)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnorm
  nlinarith [norm_nonneg (gaussianRatio t)]

theorem gaussianRatio_square_re {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1 / 2 ≤ (gaussianRatio t ^ 2).re := by
  rw [gaussianRatio_sq, Complex.inv_re, Complex.normSq_apply]
  simp only [add_re, add_im, one_re, one_im, mul_re, mul_im, I_re, I_im, ofReal_re,
    ofReal_im, zero_mul, mul_zero, one_mul, zero_add, sub_zero, add_zero]
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left ht' ht]

theorem gaussianRatio_re_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1 / 2 ≤ (gaussianRatio t).re := by
  have hs := gaussianRatio_square_re ht ht'
  have hg := (Complex.norm_mul_cos_arg (gaussianRatio t)).symm
  have hangle := gaussianRatio_arg t
  have hlt := Real.arctan_lt_pi_div_two t
  have hgt := Real.neg_pi_div_two_lt_arctan t
  have hcos : 0 < Real.cos ((gaussianRatio t).arg) := by
    apply Real.cos_pos_of_mem_Ioo
    rw [hangle]
    constructor <;> linarith [Real.pi_pos]
  have hp : 0 ≤ (gaussianRatio t).re := by rw [hg]; positivity
  rw [pow_two, Complex.mul_re] at hs
  by_contra! hf
  nlinarith [sq_nonneg (gaussianRatio t).im,
    mul_nonneg hp (sub_nonneg.mpr hf.le)]

private theorem arctan_distance (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  have h : LipschitzWith 1 Real.arctan := by
    apply lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan
    intro u
    rw [show deriv Real.arctan u = (1 + u ^ 2)⁻¹ from (Real.hasDerivAt_arctan' u).deriv]
    apply NNReal.coe_le_coe.mp
    rw [coe_nnNorm, NNReal.coe_one, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg u])
  simpa [Real.dist_eq] using h.dist_le_mul x y

theorem arg_eq_arctan_ratio {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  rw [← Complex.tan_arg, Real.arctan_tan]
  · exact Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hz)
  · exact Complex.arg_lt_pi_div_two_iff.mpr (.inl hz)

/-- A quantitative argument bound inside the right half plane. -/
theorem detector_angle_error {z w : ℂ} (hw : 1 / 2 ≤ w.re) (hwim : |w.im| ≤ 1)
    (he : ‖z - w‖ ≤ 1 / 10000) : |z.arg - w.arg| ≤ 20 * ‖z - w‖ := by
  have hre : |z.re - w.re| ≤ ‖z - w‖ := by
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z - w)
  have him : |z.im - w.im| ≤ ‖z - w‖ := by
    simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z - w)
  have hz : 1 / 4 ≤ z.re := by linarith [(abs_le.mp (hre.trans he)).1]
  have hpz : 0 < z.re := by linarith
  have hpw : 0 < w.re := by linarith
  rw [arg_eq_arctan_ratio hpz, arg_eq_arctan_ratio hpw]
  apply (arctan_distance _ _).trans
  have hid : z.im / z.re - w.im / w.re =
      (z.im - w.im) / z.re - w.im * (z.re - w.re) / (z.re * w.re) := by
    field_simp
    ring
  rw [hid]
  apply (abs_sub _ _).trans
  have h1 : |(z.im - w.im) / z.re| ≤ 4 * ‖z - w‖ := by
    rw [abs_div, abs_of_pos hpz]
    apply (div_le_iff₀ hpz).2
    nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg (z - w))]
  have h2 : |w.im * (z.re - w.re) / (z.re * w.re)| ≤ 16 * ‖z - w‖ := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hpz hpw)]
    have hden := mul_le_mul hz hw (by norm_num : (0 : ℝ) ≤ 1 / 2) hpz.le
    apply (div_le_iff₀ (mul_pos hpz hpw)).2
    have hnum := mul_le_mul hwim hre (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    apply hnum.trans
    have hd : (1 / 8 : ℝ) ≤ z.re * w.re := by linarith
    calc
      1 * ‖z - w‖ ≤ 16 * ‖z - w‖ * (1 / 8) := by linarith [norm_nonneg (z - w)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  linarith

end

end Gouy
