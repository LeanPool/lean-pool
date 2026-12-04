/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112PhysicalRotation
public import LeanPool.HalflineCapacityBounds.C112PhysicalBandWaves
public import LeanPool.HalflineCapacityBounds.C112HermiteMetaplecticModes

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter FourierTransform
open scoped ComplexConjugate InnerProductSpace

namespace C112.Hermite
open C112

private lemma mode_integrable (n : ℕ) : Integrable (fun x => (mode n x : ℂ)) volume := by
  have h : Integrable (raw n) volume := by
    unfold raw polynomialGaussian
    convert integrable_polynomial_mul_gaussian (show (0 : ℝ) < 1 / 2 by norm_num)
      (oscillatorPolynomial 1 n) using 1
    funext x
    congr 2
    ring
  convert h.ofReal.const_mul (normFactor n : ℂ)⁻¹ using 1
  funext x
  unfold mode
  rw [Complex.ofReal_div, div_eq_mul_inv]
  exact mul_comm _ _

private lemma orbital_representative (n : ℕ) :
    orbital n =ᵐ[volume] fun x => (mode n x : ℂ) := by
  unfold orbital
  apply MemLp.coeFn_toLp

private lemma input_representative (n : ℕ) :
    inputScale (orbital n) =ᵐ[volume] fun u =>
      (Real.sqrt momentumScale : ℂ) * (mode n (momentumScale * u) : ℂ) := by
  have hc := (scale_quasiMeasurePreserving momentumScale_pos.ne').ae_eq_comp
    (orbital_representative n)
  filter_upwards [dilation_apply momentumScale momentumScale_pos.ne' (orbital n), hc] with u h₁ h₂
  change dilation momentumScale momentumScale_pos.ne' (orbital n) u = _
  change orbital n (momentumScale * u) = (mode n (momentumScale * u) : ℂ) at h₂
  rw [h₁, h₂, abs_of_pos momentumScale_pos]

private def inputPhaseMode (τ : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  freePhase τ u * ((Real.sqrt momentumScale : ℂ) * (mode n (momentumScale * u) : ℂ))

private lemma inputPhaseMode_integrable (τ : ℝ) (n : ℕ) :
    Integrable (inputPhaseMode τ n) volume := by
  have hm : Measure.map (fun x : ℝ => momentumScale * x) volume =
      ENNReal.ofReal |momentumScale⁻¹| • (volume : Measure ℝ) := by
    simpa only [smul_eq_mul, Module.finrank_self, pow_one] using
      Measure.map_addHaar_smul (volume : Measure ℝ) momentumScale_pos.ne'
  have h := (mode_integrable n).smul_measure
    (c := ENNReal.ofReal |momentumScale⁻¹|) ENNReal.ofReal_ne_top
  rw [← hm] at h
  have hc : Integrable (fun x : ℝ => (mode n (momentumScale * x) : ℂ)) volume :=
    h.comp_aemeasurable (scale_quasiMeasurePreserving momentumScale_pos.ne').aemeasurable
  have h₁ := hc.const_mul (Real.sqrt momentumScale : ℂ)
  exact h₁.bdd_mul (by unfold freePhase; fun_prop)
    (Eventually.of_forall fun u => (freePhase_norm τ u).le)

private lemma inputPhaseMode_prop (τ : ℝ) (n : ℕ) :
    freePropagation τ (inputScale (orbital n)) =ᵐ[volume] inputPhaseMode τ n := by
  filter_upwards [freePropagation_apply_ae τ (inputScale (orbital n)), input_representative n]
    with u h₁ h₂
  rw [h₁, h₂]
  rfl

private lemma position_orbital_ae (τ : ℝ) (n : ℕ) :
    positionAt τ (inputScale (orbital n)) =ᵐ[volume] 𝓕⁻ (inputPhaseMode τ n) := by
  let Q := freePropagation τ (inputScale (orbital n))
  have hQ : Integrable (fun u => Q u) volume :=
    (inputPhaseMode_integrable τ n).congr (inputPhaseMode_prop τ n).symm
  change (fun y => (𝓕⁻ Q : FullLine) y) =ᵐ[volume] _
  exact (inverse_fourier_L2_ae_integral Q hQ).mono fun y hy =>
    hy.trans (Real.fourierInv_congr_ae (inputPhaseMode_prop τ n) y)

private lemma postChirp_phase (τ y : ℝ) :
    freePhase (τ / (2 * Real.sqrt 3)) y = Complex.exp (-chirp τ * (y : ℂ) ^ 2 / 2) := by
  unfold freePhase chirp
  congr 1
  push_cast
  ring

/-- The common Gaussian scalar of the two unitary metaplectic transports.
It is independent of the Hermite index. -/
def rotationScalar (τ : ℝ) : ℂ :=
  (Real.sqrt |outputScale τ| : ℂ) *
    (Real.sqrt momentumScale : ℂ) * (momentumScale⁻¹ : ℝ) *
      ((Real.pi : ℂ) / ((1 + chirp τ) / 2)) ^ (1 / 2 : ℂ)

private lemma position_rotation_formula (τ : ℝ) (hτ : τ ^ 2 = 1) (n : ℕ) (y : ℝ) :
    freePhase (τ / (2 * Real.sqrt 3)) y * (Real.sqrt |outputScale τ| : ℂ) *
      𝓕⁻ (inputPhaseMode τ n) (rotatedFourierCoordinate τ y) =
    (rotationScalar τ * phase τ ^ n) * (mode n y : ℂ) := by
  let k : ℂ := (Real.sqrt momentumScale : ℂ) * (normFactor n : ℂ)⁻¹
  have he : inputPhaseMode τ n = fun u => k * (freePhase τ u * (raw n (momentumScale * u) : ℂ))
    := by
    funext u
    unfold inputPhaseMode mode k
    push_cast
    ring
  rw [he]
  have hconst (v : ℝ) : 𝓕⁻ (fun u => k * (freePhase τ u * (raw n (momentumScale * u) : ℂ))) v =
      k * 𝓕⁻ (fun u => freePhase τ u * (raw n (momentumScale * u) : ℂ)) v := by
    simp_rw [Real.fourierInv_eq', smul_eq_mul, ← mul_left_comm k, integral_const_mul]
  rw [hconst, postChirp_phase]
  have hraw := raw_free_fourierInv τ hτ y n
  change Complex.exp (-chirp τ * (y : ℂ) ^ 2 / 2) *
    𝓕⁻ (fun u => freePhase τ u * (raw n (momentumScale * u) : ℂ)) (rotatedFourierCoordinate τ
      y) = _ at hraw
  rw [show Complex.exp (-chirp τ * (y : ℂ) ^ 2 / 2) * (Real.sqrt |outputScale τ| : ℂ) *
      (k * 𝓕⁻ (fun u => freePhase τ u * (raw n (momentumScale * u) : ℂ))
          (rotatedFourierCoordinate τ y)) =
    (Real.sqrt |outputScale τ| : ℂ) * k *
      (Complex.exp (-chirp τ * (y : ℂ) ^ 2 / 2) *
        𝓕⁻ (fun u => freePhase τ u * (raw n (momentumScale * u) : ℂ))
          (rotatedFourierCoordinate τ y)) by ring, hraw]
  unfold rotationScalar k mode
  push_cast
  rw [Complex.real_smul, Complex.ofReal_inv]
  ring

private theorem rotation_orbital_ae (τ : ℝ) (hτ : τ ^ 2 = 1) (n : ℕ) :
    rotation τ hτ (orbital n) =ᵐ[volume] fun y =>
      (rotationScalar τ * phase τ ^ n) * (mode n y : ℂ) := by
  let P := positionAt τ (inputScale (orbital n))
  have hc := (scale_quasiMeasurePreserving (outputScale_ne_zero τ hτ)).ae_eq_comp
    (position_orbital_ae τ n)
  filter_upwards [outputFrame_apply_ae τ hτ P, hc] with y h₁ h₂
  change outputFrame τ hτ P y = _
  change P (outputScale τ * y) = 𝓕⁻ (inputPhaseMode τ n) (outputScale τ * y) at h₂
  rw [outputScale_mul] at h₂
  rw [h₁, h₂]
  exact position_rotation_formula τ hτ n y

/-- The actual unitary that intertwines the endpoint cut acts diagonally on
the normalized, full-line Hermite functions, with the literal cube-root phase. -/
theorem rotation_orbital (τ : ℝ) (hτ : τ ^ 2 = 1) (n : ℕ) :
    rotation τ hτ (orbital n) = (rotationScalar τ * phase τ ^ n) • orbital n := by
  apply Lp.ext
  filter_upwards [rotation_orbital_ae τ hτ n, orbital_representative n,
    Lp.coeFn_smul (rotationScalar τ * phase τ ^ n) (orbital n)] with y h₁ h₂ h₃
  rw [h₁, h₃]
  change _ = (rotationScalar τ * phase τ ^ n) * orbital n y
  rw [h₂]

end C112.Hermite

end
