/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteMoments
public import LeanPool.HalflineCapacityBounds.C112BandUniqueness
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-! Completeness of the actual normalized full-line Hermite orbitals.
Gaussian damping allows integration of the exponential series, and Fourier
uniqueness recovers the orbital from its vanishing transform. -/

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Polynomial
open scoped ComplexConjugate InnerProductSpace FourierTransform

namespace C112.Hermite

private lemma linear_abs_le_gaussian (c x : ℝ) :
    c * |x| ≤ x ^ 2 / 4 + c ^ 2 := by
  nlinarith [sq_nonneg (|x| - 2 * c), sq_abs x]

private lemma gaussian_exponential_envelope_memLp (c : ℝ) :
    MemLp (fun x : ℝ => Real.exp (-x ^ 2 / 2 + c * |x|)) 2 volume := by
  have hg : MemLp (fun x : ℝ => Real.exp (c ^ 2) * Real.exp (-x ^ 2 / 4)) 2 volume := by
    have h := (polynomialGaussian_memLp (show (0 : ℝ) < 1 / 2 by norm_num) (1 : Polynomial
      ℝ)).const_mul
      (Real.exp (c ^ 2))
    convert h using 1
    funext x
    simp only [polynomialGaussian, eval_one, one_mul]
    congr 2
    ring
  apply hg.mono'
  · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-x ^ 2 / 2 + c *
    |x|))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [linear_abs_le_gaussian c x]

private lemma dampedOrbital_exponential_integrable (F : Wave) (c : ℝ) :
    Integrable (fun x => ‖dampedOrbital F x‖ * Real.exp (c * |x|)) volume := by
  have h := (Lp.memLp F).norm.integrable_mul (gaussian_exponential_envelope_memLp c)
  convert h using 1
  funext x
  simp only [dampedOrbital, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rw [mul_assoc, ← Real.exp_add]

private lemma dampedOrbital_measurable (F : Wave) : AEStronglyMeasurable (dampedOrbital F) volume :=
  (Lp.memLp F).aestronglyMeasurable.mul
    (by fun_prop : Continuous (fun x : ℝ => (Real.exp (-x ^ 2 / 2) : ℂ))).aestronglyMeasurable

private lemma dampedOrbital_integrable (F : Wave) : Integrable (dampedOrbital F) volume := by
  have h : Integrable (fun x => ‖dampedOrbital F x‖) volume := by
    simpa using dampedOrbital_exponential_integrable F 0
  exact h.mono' (dampedOrbital_measurable F) (Eventually.of_forall fun _ => le_rfl)

/-- A Gaussian-damped orbital orthogonal to all literal modes has zero
exponential transform throughout the complex plane. -/
theorem dampedOrbital_exponential_zero (F : Wave) (h : ∀ n, ⟪orbital n, F⟫_ℂ = 0) (z : ℂ) :
    (∫ x, dampedOrbital F x * Complex.exp (z * (x : ℂ))) = 0 := by
  let G := dampedOrbital F
  let T : ℕ → ℝ → ℂ := fun n x => G x * ((z * (x : ℂ)) ^ n / (n.factorial : ℂ))
  let b : ℕ → ℝ → ℝ := fun n x => ‖G x‖ * ((‖z‖ * |x|) ^ n / (n.factorial : ℝ))
  have hmeas : ∀ n, AEStronglyMeasurable (T n) volume := by
    intro n
    exact (dampedOrbital_measurable F).mul
      (by fun_prop : Continuous (fun x : ℝ => (z * (x : ℂ)) ^ n / (n.factorial :
        ℂ))).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ x ∂volume, ‖T n x‖ ≤ b n x := by
    intro n
    apply Eventually.of_forall
    intro x
    simp only [T, b, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, le_refl]
  have hsum : ∀ x, HasSum (fun n => b n x) (‖G x‖ * Real.exp (‖z‖ * |x|)) := by
    intro x
    simpa only [← Real.exp_eq_exp_ℝ, b] using
      (NormedSpace.expSeries_div_hasSum_exp (‖z‖ * |x|)).mul_left ‖G x‖
  have hlim : ∀ x, HasSum (fun n => T n x) (G x * Complex.exp (z * (x : ℂ))) := by
    intro x
    simpa only [← Complex.exp_eq_exp_ℂ, T] using
      (NormedSpace.expSeries_div_hasSum_exp (z * (x : ℂ))).mul_left (G x)
  have hi : Integrable (fun x => ∑' n, b n x) volume := by
    convert dampedOrbital_exponential_integrable F ‖z‖ using 1
    funext x
    exact (hsum x).tsum_eq
  have hmain := hasSum_integral_of_dominated_convergence b hmeas hbound
    (Eventually.of_forall (fun x => (hsum x).summable)) hi (Eventually.of_forall hlim)
  have hzero : ∀ n, (∫ x, T n x) = 0 := by
    intro n
    have he : T n = fun x => (z ^ n / (n.factorial : ℂ)) * (G x * (x : ℂ) ^ n) := by
      funext x
      dsimp [T]
      rw [mul_pow]
      ring
    rw [he, integral_const_mul, dampedOrbital_moments F h n, mul_zero]
  have hz : HasSum (fun n => ∫ x, T n x) 0 :=
    by simpa only [hzero] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  exact hmain.unique hz

/-- No nonzero full-line wavefunction is orthogonal to all actual Hermite modes. -/
theorem actualHermite_orthogonal_eq_zero (F : Wave) (h : ∀ n, ⟪orbital n, F⟫_ℂ = 0) : F = 0 := by
  have hf : 𝓕 (dampedOrbital F) = 0 := by
    funext ξ
    let z : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    have he := dampedOrbital_exponential_zero F h z
    rw [Real.fourier_eq']
    convert he using 1
    congr 1
    funext x
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 1
    congr 1
    simp only [RCLike.inner_apply, conj_trivial, z]
    push_cast
    ring
  have he := C112.ae_eq_zero_of_fourier_eq_zero (dampedOrbital_integrable F) hf
  apply Lp.ext
  filter_upwards [he, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with x hx h0
  change F x * (Real.exp (-x ^ 2 / 2) : ℂ) = 0 at hx
  rw [h0]
  exact (mul_eq_zero.mp hx).resolve_right (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

theorem actualHermite_orthogonalComplement_eq_bot :
    (Submodule.span ℂ (Set.range orbital)).orthogonal = ⊥ := by
  apply eq_bot_iff.mpr
  intro F hF
  apply actualHermite_orthogonal_eq_zero F
  intro j
  exact (Submodule.mem_orthogonal _ _).mp hF _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The genuine orthonormal basis of actual, normalized Hermite Gaussians. -/
def actualHermiteBasis : HilbertBasis ℕ ℂ Wave :=
  HilbertBasis.mkOfOrthogonalEqBot actualHermite_orthonormal
    actualHermite_orthogonalComplement_eq_bot

@[simp] theorem actualHermiteBasis_apply (n : ℕ) : actualHermiteBasis n = orbital n := by
  rw [actualHermiteBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end C112.Hermite
