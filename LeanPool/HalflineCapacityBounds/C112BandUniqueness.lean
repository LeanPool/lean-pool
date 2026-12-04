/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112BandParity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Literal bounded-band Fourier integrals and the uniqueness step in C112 Appendix B.1. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped FourierTransform ContDiff Topology
open Filter Metric

namespace C112

/-- The entire extension of a bounded-interval Fourier integral with the manuscript's sign. -/
def boundedFourierIntegral (a b : ℝ) (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioo a b, Complex.exp (Complex.I * (t : ℂ) * z) * g t

/-- The exact integral in (B.3). -/
abbrev bandFourierIntegral (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  boundedFourierIntegral (-1) 1 g z

theorem boundedFourierIntegral_entire {a b : ℝ} {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioo a b)) :
    AnalyticOnNhd ℂ (boundedFourierIntegral a b g) univ := by
  rw [Complex.analyticOnNhd_univ_iff_differentiable]
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let R : ℝ := |a| + |b|
  have hR : 0 ≤ R := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have htR : ∀ᵐ t : ℝ ∂μ, ‖Complex.I * (t : ℂ)‖ ≤ R := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by dsimp [R]; linarith [neg_abs_le a, abs_nonneg b, ht.1],
      by dsimp [R]; linarith [le_abs_self b, abs_nonneg a, ht.2]⟩
  let K (z : ℂ) (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ) * z)
  have hKm (z : ℂ) : AEStronglyMeasurable (K z) μ := by
    apply Continuous.aestronglyMeasurable
    dsimp [K]
    fun_prop
  have hKbound (S : ℝ) (hS : 0 ≤ S) (z : ℂ) (hz : ‖z‖ ≤ S) :
      ∀ᵐ t ∂μ, ‖K z t‖ ≤ Real.exp (R * S) := by
    filter_upwards [htR] with t ht
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul]
    exact mul_le_mul ht hz (norm_nonneg _) hR
  intro z₀
  let S : ℝ := ‖z₀‖ + 1
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hS₀ : ‖z₀‖ ≤ S := le_add_of_nonneg_right zero_le_one
  let D (z : ℂ) (t : ℝ) : ℂ := K z t * (Complex.I * (t : ℂ)) * g t
  have hD (z : ℂ) : AEStronglyMeasurable (D z) μ := by
    apply ((hKm z).mul _).mul hg.aestronglyMeasurable
    exact (show Continuous (fun t : ℝ ↦ Complex.I * (t : ℂ)) by fun_prop).aestronglyMeasurable
  have hz₀ : ball (0 : ℂ) S ∈ 𝓝 z₀ :=
    isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; change ‖z₀‖ < ‖z₀‖ + 1; linarith)
  have hb : Integrable (fun t ↦ (Real.exp (R * S) * R) * ‖g t‖) μ :=
    hg.norm.const_mul _
  have hb' : ∀ᵐ t ∂μ, ∀ z ∈ ball (0 : ℂ) S,
      ‖D z t‖ ≤ (Real.exp (R * S) * R) * ‖g t‖ := by
    filter_upwards [htR] with t ht z hz
    have hz' : ‖z‖ ≤ S := (mem_ball_zero_iff.mp hz).le
    have hk : ‖K z t‖ ≤ Real.exp (R * S) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]
      exact mul_le_mul ht hz' (norm_nonneg _) hR
    change ‖K z t * (Complex.I * (t : ℂ)) * g t‖ ≤ _
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hk ht (norm_nonneg _) (Real.exp_nonneg _))
      (norm_nonneg _)
  have hderiv (z : ℂ) (t : ℝ) : HasDerivAt (fun w ↦ K w t * g t) (D z t) z := by
    simpa [K, D] using
      (((hasDerivAt_id z).const_mul (Complex.I * (t : ℂ))).cexp.mul_const (g t))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) hz₀
    (Filter.Eventually.of_forall fun z ↦ (hKm z).mul hg.aestronglyMeasurable)
    (hg.bdd_mul (hKm z₀) (hKbound S hS z₀ hS₀)) (hD z₀)
    hb' hb (Filter.Eventually.of_forall fun t z _ ↦ hderiv z t)).2.differentiableAt

/-- Fourier uniqueness for integrable densities, via the Fourier pairing against Schwartz tests. -/
theorem ae_eq_zero_of_fourier_eq_zero {f : ℝ → ℂ} (hf : Integrable f)
    (hzero : 𝓕 f = 0) : f =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ : SchwartzMap ℝ ℂ := hs'.toSchwartzMap hg'
  let ψ : SchwartzMap ℝ ℂ := 𝓕⁻ φ
  have hψ : 𝓕 (ψ : ℝ → ℂ) = (φ : ℝ → ℂ) := by
    change ((𝓕 ψ : SchwartzMap ℝ ℂ) : ℝ → ℂ) = φ
    rw [show 𝓕 ψ = φ from FourierTransform.fourier_fourierInv_eq φ]
  have hvec (p : ℝ → ℂ) (w : ℝ) :
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) p w = 𝓕 p w := by
    rw [VectorFourier.fourierIntegral, Real.fourier_eq]
    simp only [innerₗ_apply_apply]
  have hpair : (∫ ξ, 𝓕 f ξ * ψ ξ) = ∫ x, f x * 𝓕 (ψ : ℝ → ℂ) x := by
    simpa only [flip_innerₗ, hvec, smul_eq_mul] using
      (VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) (ν := (volume : Measure ℝ)) Real.continuous_fourierChar
        (show Continuous (fun p : ℝ × ℝ ↦ (innerₗ ℝ) p.1 p.2)
          from continuous_inner) hf ψ.integrable)
  rw [hzero, hψ] at hpair
  convert hpair.symm using 1
  · apply integral_congr_ae
    filter_upwards with x
    change g x • f x = f x * (g x : ℂ)
    rw [Complex.real_smul, mul_comm]
  · simp

theorem boundedFourierIntegral_ae_eq_zero {a b : ℝ} {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioo a b)) (hzero : boundedFourierIntegral a b g = 0) :
    g =ᵐ[volume.restrict (Ioo a b)] 0 := by
  classical
  let f := (Ioo a b).indicator g
  have hf : Integrable f := hg.integrable_indicator measurableSet_Ioo
  have hy : 𝓕 f = 0 := by
    funext y
    rw [Real.fourier_real_eq_integral_exp_smul]
    calc
      _ = boundedFourierIntegral a b g ((-2 * Real.pi * y : ℝ) : ℂ) := by
        rw [boundedFourierIntegral, ← integral_indicator measurableSet_Ioo]
        unfold f
        congr 1
        funext t
        rw [smul_eq_mul, indicator_mul_right]
        congr 1
        congr 1
        push_cast
        ring
      _ = 0 := congrFun hzero _
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
    ae_restrict_of_ae (s := Ioo a b) (ae_eq_zero_of_fourier_eq_zero hf hy)] with t ht hh
  simpa [f, indicator_of_mem ht] using hh

/-- Dividing the Appendix B.1 adjoint relation into even and odd parts and applying
Fourier uniqueness gives almost-everywhere zero for both original amplitudes. -/
theorem bandFourierIntegral_pair_ae_zero {a b : ℝ} (hab : a < b) {g h : ℝ → ℂ}
    (hg : IntegrableOn g (Ioo (-1 : ℝ) 1)) (hh : IntegrableOn h (Ioo (-1 : ℝ) 1))
    (hzero : ∀ᵐ u : ℝ ∂volume.restrict (Ioo a b),
      bandFourierIntegral g ((u : ℂ) ^ 2) + (u : ℂ) * bandFourierIntegral h ((u : ℂ) ^ 2) = 0) :
    g =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 ∧
      h =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 := by
  obtain ⟨hgzero, hHzero⟩ := band_entire_pair_zero hab
    (boundedFourierIntegral_entire hg) (boundedFourierIntegral_entire hh) hzero
  exact ⟨boundedFourierIntegral_ae_eq_zero hg hgzero,
    boundedFourierIntegral_ae_eq_zero hh hHzero⟩

end C112

end

end
