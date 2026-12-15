/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.BDefs
public import LeanPool.DeBruijnNewman.RiemannMellin

/-!
# `Ξ_κ` as a Gaussian average of `ξ` (milestone B0')

On the line `Re z = 2` (`κ > 0`, `w ∈ ℂ`):

    √(πκ) · Ξ_κ(w) = ∫_ℝ ξ(2 + iv) e^{(w − 2 − iv)²/κ} dv.

No contour shift is needed: by Fubini's theorem and the Gaussian integral with complex
coefficients, `∫ cos((2v − 3i)u) e^{(w−2−iv)²/κ} dv = √(πκ) e^{−κu²} cosh((2w − 1)u)`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace DBN

/-- `(w − 2 − iv)²/κ` as a quadratic polynomial in `v`. -/
lemma gauss_exponent (κ : ℝ) (w : ℂ) (v : ℝ) :
    (w - 2 - I * v) ^ 2 / κ =
      (-(κ : ℂ)⁻¹) * (v : ℂ) ^ 2 + (-2 * I * (w - 2) / κ) * v + (w - 2) ^ 2 / κ := by
  have : (w - 2 - I * v) ^ 2 = (w - 2) ^ 2 - 2 * I * (w - 2) * v + I ^ 2 * v ^ 2 := by ring
  rw [this, I_sq]
  ring

lemma integrable_gauss {κ : ℝ} (hκ : 0 < κ) (w : ℂ) :
    Integrable (fun v : ℝ ↦ cexp ((w - 2 - I * v) ^ 2 / κ)) := by
  have hb : (-(κ : ℂ)⁻¹).re < 0 := by
    have : (-(κ : ℂ)⁻¹).re = -κ⁻¹ := by simp
    rw [this]; exact neg_neg_of_pos (inv_pos.mpr hκ)
  have := integrable_cexp_quadratic' hb (-2 * I * (w - 2) / κ) ((w - 2) ^ 2 / κ)
  refine this.congr (Eventually.of_forall fun v ↦ ?_)
  simp only
  rw [gauss_exponent]

lemma exp_sign_gauss_eq (κ : ℝ) (w : ℂ) (u : ℝ) (σ : ℂ) (v : ℝ) :
    cexp (σ * (((2 : ℂ) * v - 3 * I) * u) * I) * cexp ((w - 2 - I * v) ^ 2 / κ) =
      cexp ((-(κ : ℂ)⁻¹) * (v : ℂ) ^ 2 + (2 * σ * u * I - 2 * I * (w - 2) / κ) * v +
        ((w - 2) ^ 2 / κ + 3 * σ * u)) := by
  rw [← Complex.exp_add, gauss_exponent]
  congr! 1
  linear_combination (-3 * σ * (u : ℂ)) * I_sq

lemma integrable_exp_sign_gauss {κ : ℝ} (hκ : 0 < κ) (w : ℂ) (u : ℝ) (σ : ℂ) :
    Integrable (fun v : ℝ ↦
      cexp (σ * (((2 : ℂ) * v - 3 * I) * u) * I) * cexp ((w - 2 - I * v) ^ 2 / κ)) := by
  have hb : (-(κ : ℂ)⁻¹).re < 0 := by
    have : (-(κ : ℂ)⁻¹).re = -κ⁻¹ := by simp
    rw [this]; exact neg_neg_of_pos (inv_pos.mpr hκ)
  exact (integrable_cexp_quadratic' hb _ _).congr
    (Eventually.of_forall fun v ↦ (exp_sign_gauss_eq κ w u σ v).symm)

/-- The Gaussian integral, for each sign. -/
lemma integral_exp_sign_gauss {κ : ℝ} (hκ : 0 < κ) (w : ℂ) (u : ℝ) (σ : ℂ) (hσ : σ ^ 2 = 1) :
    ∫ v : ℝ, cexp (σ * (((2 : ℂ) * v - 3 * I) * u) * I) * cexp ((w - 2 - I * v) ^ 2 / κ) =
      (Real.sqrt (Real.pi * κ) : ℂ) * cexp (σ * (2 * w - 1) * u - κ * u ^ 2) := by
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hb : (-(κ : ℂ)⁻¹).re < 0 := by
    have : (-(κ : ℂ)⁻¹).re = -κ⁻¹ := by simp
    rw [this]; exact neg_neg_of_pos (inv_pos.mpr hκ)
  simp_rw [exp_sign_gauss_eq κ w u σ]
  rw [integral_cexp_quadratic hb]
  have hsq : ((Real.pi : ℂ) / -(-(κ : ℂ)⁻¹)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi * κ) : ℂ) := by
    rw [neg_neg, div_inv_eq_mul, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ Real.pi * κ)]
    push_cast
    ring_nf
  rw [hsq]
  congr! 1
  congr! 1
  field_simp
  linear_combination 4 * ((κ : ℂ) * σ * (u : ℂ) - (w - 2)) ^ 2 * I_sq -
    4 * (κ : ℂ) ^ 2 * (u : ℂ) ^ 2 * hσ

/-- `∫ cos((2v − 3i)u) e^{(w−2−iv)²/κ} dv = √(πκ) e^{−κu²} cosh((2w−1)u)`. -/
lemma integral_cos_gauss {κ : ℝ} (hκ : 0 < κ) (w : ℂ) (u : ℝ) :
    ∫ v : ℝ, Complex.cos (((2 : ℂ) * v - 3 * I) * u) * cexp ((w - 2 - I * v) ^ 2 / κ) =
      (Real.sqrt (Real.pi * κ) : ℂ) * (((Real.exp (-κ * u ^ 2) : ℝ) : ℂ) *
        Complex.cosh ((2 * w - 1) * u)) := by
  have hcos : ∀ v : ℝ,
      Complex.cos (((2 : ℂ) * v - 3 * I) * u) * cexp ((w - 2 - I * v) ^ 2 / κ) =
      (cexp (1 * (((2 : ℂ) * v - 3 * I) * u) * I) * cexp ((w - 2 - I * v) ^ 2 / κ) +
       cexp ((-1) * (((2 : ℂ) * v - 3 * I) * u) * I) * cexp ((w - 2 - I * v) ^ 2 / κ)) / 2 := by
    intro v
    simp only [Complex.cos, one_mul, neg_mul]
    ring
  simp_rw [hcos]
  rw [integral_div, integral_add (integrable_exp_sign_gauss hκ w u 1)
    (integrable_exp_sign_gauss hκ w u (-1)),
    integral_exp_sign_gauss hκ w u 1 (by norm_num),
    integral_exp_sign_gauss hκ w u (-1) (by norm_num)]
  simp only [Complex.cosh, Complex.ofReal_exp]
  rw [show (1 : ℂ) * (2 * w - 1) * u - κ * u ^ 2 = (2 * w - 1) * u + ((-κ * u ^ 2 : ℝ) : ℂ) by
      push_cast; ring,
    show (-1 : ℂ) * (2 * w - 1) * u - κ * u ^ 2 = -((2 * w - 1) * u) + ((-κ * u ^ 2 : ℝ) : ℂ) by
      push_cast; ring,
    Complex.exp_add, Complex.exp_add]
  ring

lemma riemannXi_two_add (v : ℝ) : riemannXi (2 + I * v) = 8 * H 0 (2 * v - 3 * I) := by
  rw [H_zero_eq_riemannXi]
  have : (1 + I * (2 * (v : ℂ) - 3 * I)) / 2 = 2 + I * v := by
    have h : I * (2 * (v : ℂ) - 3 * I) = 2 * I * v - 3 * I ^ 2 := by ring
    rw [h, I_sq]; ring
  rw [this]; ring

lemma H_zero_eq (Z : ℂ) : H 0 Z = ∫ u in Ioi (0 : ℝ), (Φ u : ℂ) * Complex.cos (Z * u) := by
  simp [H]

/-- The integrand in the application of Fubini's theorem. -/
def FG (κ : ℝ) (w : ℂ) (u v : ℝ) : ℂ :=
  (Φ u : ℂ) * Complex.cos (((2 : ℂ) * v - 3 * I) * u) * cexp ((w - 2 - I * v) ^ 2 / κ)

lemma integrable_FG {κ : ℝ} (hκ : 0 < κ) (w : ℂ) :
    Integrable (Function.uncurry (FG κ w)) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have h1 : Integrable (fun u : ℝ ↦ |Φ u| * Real.exp (3 * |u|)) (volume.restrict (Ioi 0)) := by
    have := (admissible_expSq_Φ 0).2 3
    refine this.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    simp [abs_of_pos (mem_Ioi.mp hu)]
  have h2 : Integrable (fun v : ℝ ↦ ‖cexp ((w - 2 - I * v) ^ 2 / κ)‖) :=
    (integrable_gauss hκ w).norm
  refine (h1.mul_prod h2).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    have hΦ : Measurable fun p : ℝ × ℝ ↦ (Φ p.1 : ℂ) :=
      Complex.measurable_ofReal.comp (measurable_Φ.comp measurable_fst)
    have hc : Continuous fun p : ℝ × ℝ ↦ Complex.cos (((2 : ℂ) * p.2 - 3 * I) * p.1) := by
      fun_prop
    have he : Continuous fun p : ℝ × ℝ ↦ cexp ((w - 2 - I * p.2) ^ 2 / κ) := by fun_prop
    exact (hΦ.mul hc.measurable).mul he.measurable
  · refine Eventually.of_forall fun p ↦ ?_
    obtain ⟨u, v⟩ := p
    simp only [Function.uncurry_apply_pair, FG]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    refine (norm_cos_le_exp _).trans (Real.exp_le_exp.mpr (le_of_eq ?_))
    simp [Complex.mul_im, abs_mul]

/-- **B0'**: `√(πκ) Ξ_κ(w) = ∫ ξ(2 + iv) e^{(w−2−iv)²/κ} dv`. -/
theorem integral_xi_gauss {κ : ℝ} (hκ : 0 < κ) (w : ℂ) :
    ∫ v : ℝ, riemannXi (2 + I * v) * cexp ((w - 2 - I * v) ^ 2 / κ) =
      (Real.sqrt (Real.pi * κ) : ℂ) * Ξ κ w := by
  have step1 : ∀ v : ℝ, riemannXi (2 + I * v) * cexp ((w - 2 - I * v) ^ 2 / κ) =
      8 * ∫ u in Ioi (0 : ℝ), FG κ w u v := by
    intro v
    rw [riemannXi_two_add, H_zero_eq, mul_assoc, ← integral_mul_const]
    rfl
  simp_rw [step1]
  rw [integral_const_mul, ← integral_integral_swap (integrable_FG hκ w)]
  have step2 : ∀ u : ℝ, ∫ v : ℝ, FG κ w u v =
      (Real.sqrt (Real.pi * κ) : ℂ) * (((Real.exp (-κ * u ^ 2) * Φ u : ℝ) : ℂ) *
        Complex.cos ((-I * (2 * w - 1)) * u)) := by
    intro u
    have e : (fun v : ℝ ↦ FG κ w u v) = fun v : ℝ ↦ (Φ u : ℂ) *
        (Complex.cos (((2 : ℂ) * v - 3 * I) * u) * cexp ((w - 2 - I * v) ^ 2 / κ)) := by
      funext v; simp only [FG]; ring
    rw [e, integral_const_mul, integral_cos_gauss hκ w u]
    have hc : Complex.cos ((-I * (2 * w - 1)) * u) = Complex.cosh ((2 * w - 1) * u) := by
      rw [show (-I * (2 * w - 1)) * (u : ℂ) = -((2 * w - 1) * u * I) by ring, Complex.cos_neg,
        Complex.cos_mul_I]
    rw [hc]
    push_cast
    ring
  simp_rw [step2]
  rw [integral_const_mul, Ξ, H]
  ring

end DBN
