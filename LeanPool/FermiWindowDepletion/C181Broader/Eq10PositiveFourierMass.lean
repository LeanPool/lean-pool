/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.Fourier.Inversion

/-! A Gaussian proof of finite mass for a nonnegative classical Fourier transform.
Applied to the autocorrelation of an L¹ ∩ L² coefficient, this is the step
which can recover global L² wave mass without importing the Schwartz unitary.
The autocorrelation identification itself is not claimed by this lemma. -/
public section
noncomputable section
open Filter MeasureTheory Complex Module Real
open scoped Topology FourierTransform RealInnerProductSpace Complex

namespace C181Broader
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Gaussian damped integral of the raw Fourier transform converges to the original
value at a continuity point. No integrability of that transform is assumed. -/
theorem heatFourier_readback {f : V → ℂ} (hf : Integrable f) {v : V}
    (hcont : ContinuousAt f v) :
    Tendsto (fun (c : ℝ) => ∫ w : V,
      cexp (- c⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪v, w⟫) • (𝓕 f) w)
      atTop (𝓝 (f v)) := by
  apply (Real.tendsto_integral_gaussian_smul' hf hcont).congr'
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  symm
  calc
    _ = ∫ w : V, 𝓕 (fun w : V => cexp (- c⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪v, w⟫)) w • f w := by
      have J : Integrable (fun w : V => cexp (- c⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪v, w⟫)) :=
        GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _
      simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
        Real.continuous_fourierChar continuous_inner J hf).symm
    _ = _ := by
      congr with w
      rw [fourier_gaussian_innerProductSpace' (by simpa)]
      congr
      · simp
      · simp; ring

/-- If the classical transform of an L¹ function continuous at zero is pointwise
real nonnegative, it is integrable and its total mass is exactly the original
value at zero. The key L¹ output is *proved*, not premised. -/
theorem positiveFourier_mass {f : V → ℂ} (hf : Integrable f)
    (h0 : ContinuousAt f 0) (hp : ∀ w, 𝓕 f w = (‖𝓕 f w‖ : ℂ)) :
    Integrable (𝓕 f : V → ℂ) ∧ (∫ w, 𝓕 f w) = f 0 := by
  let r (n : ℕ) : ℝ := ↑(n + 1)
  have rpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have rtop : Tendsto r atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  let G (n : ℕ) (w : V) : ℂ := Complex.exp (- (r n : ℂ)⁻¹ * ‖w‖^2) * 𝓕 f w
  have fc : Continuous (𝓕 f : V → ℂ) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have Gi (n : ℕ) : Integrable (G n) := by
    have J : Integrable (fun w : V => Complex.exp (- (r n : ℂ)⁻¹ * ‖w‖^2)) := by
      simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := V) (b := (r n : ℂ)⁻¹) (by simpa using inv_pos.mpr (rpos n)) 0 (0 : V)
    exact J.mul_bdd fc.aestronglyMeasurable
      (Eventually.of_forall (Real.norm_fourier_le_integral_norm f))
  have glim (w : V) : Tendsto (fun n => G n w) atTop (𝓝 (𝓕 f w)) := by
    have e : Tendsto (fun n => - (r n : ℂ)⁻¹ * (‖w‖ : ℂ)^2) atTop (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_zero, neg_zero,
        zero_mul] using
        (((tendsto_inv_atTop_zero.comp rtop).ofReal.neg).mul_const ((‖w‖ : ℂ)^2))
    simpa [G] using e.cexp.mul_const (𝓕 f w)
  have heat : Tendsto (fun n => ∫ w, G n w) atTop (𝓝 (f 0)) := by
    apply ((heatFourier_readback hf h0).comp rtop).congr
    intro n
    apply integral_congr_ae
    filter_upwards with w
    simp [G, smul_eq_mul]
  have Gpos (n : ℕ) (w : V) : (G n w).re = ‖G n w‖ := by
    have key : G n w = ((Real.exp (-(r n)⁻¹ * ‖w‖^2) * ‖𝓕 f w‖ : ℝ) : ℂ) := by
      change _ * 𝓕 f w = _
      conv_lhs => rhs; rw [hp w]
      simp [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_inv,
        Complex.ofReal_pow]
    rw [key, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm (n : ℕ) : (∫ w, G n w).re = ∫ w, ‖G n w‖ := by
    calc
      _ = ∫ w, (G n w).re := by
        simpa only [RCLike.re_eq_complex_re] using (integral_re (Gi n)).symm
      _ = _ := integral_congr_ae (Eventually.of_forall (Gpos n))
  have tenn : Tendsto (fun n => ∫⁻ w, ‖G n w‖ₑ) atTop (𝓝 (ENNReal.ofReal (f 0).re)) := by
    apply ((ENNReal.continuous_ofReal.tendsto _).comp
      (Complex.continuous_re.continuousAt.tendsto.comp heat)).congr
    intro n
    change ENNReal.ofReal (∫ w, G n w).re = _
    rw [hnorm, ofReal_integral_norm_eq_lintegral_eNorm (Gi n)]
  have ff : Integrable (𝓕 f : V → ℂ) := by
    refine ⟨fc.aestronglyMeasurable, ?_⟩
    change (∫⁻ w, ‖𝓕 f w‖ₑ) < ⊤
    have h : (∫⁻ w, ‖𝓕 f w‖ₑ) ≤ liminf (fun n => ∫⁻ w, ‖G n w‖ₑ) atTop := calc
      _ = ∫⁻ w, liminf (fun n => ‖G n w‖ₑ) atTop :=
        lintegral_congr (fun w => (glim w).eNorm.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' (fun n => (Gi n).aestronglyMeasurable.aemeasurable.eNorm)
    rw [tenn.liminf_eq] at h
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨ff, ?_⟩
  simpa [Real.fourierInv_eq] using hf.fourierInv_fourier_eq ff h0

end C181Broader
