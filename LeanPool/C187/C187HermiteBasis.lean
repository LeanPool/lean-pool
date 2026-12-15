/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermiteForm
public import LeanPool.HalflineCapacityBounds.C112HermiteBasis
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Normalization and completeness of the literal Pass B scalar Hermite orbitals.
The physicists' and probabilists' polynomial conventions agree after the
explicit rescaling proved below. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial
open scoped ComplexConjugate InnerProductSpace

namespace C187.PassB

private theorem probabilist_derivative (n : ℕ) :
    derivative (hermite (n + 1)) = C (n + 1 : ℤ) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih, derivative_C_mul]
    simp only [Nat.cast_succ, map_add, C_1, hermite_succ n]
    ring

private theorem physicist_eval (n : ℕ) (x : ℝ) :
    (C112.Hermite.oscillatorPolynomial 1 n).eval x =
      (Real.sqrt 2) ^ n * aeval (Real.sqrt 2 * x) (hermite n) := by
  have htwo : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [C112.Hermite.oscillatorPolynomial_succ, hermite_one]
    simp only [C112.Hermite.oscillatorPolynomial_zero, derivative_one, mul_one, sub_zero,
      eval_mul, eval_C, eval_X, aeval_X, pow_one]
    rw [← mul_assoc, ← pow_two, htwo]
  | more n ih ih' =>
    change (C112.Hermite.oscillatorPolynomial 1 (n + 1 + 1)).eval x = _
    rw [C112.Hermite.oscillatorPolynomial_succ 1 (n + 1),
      C112.Hermite.oscillatorPolynomial_derivative 1 n]
    simp only [eval_sub, eval_mul, eval_C, eval_X, mul_one]
    rw [ih, ih', hermite_succ (n + 1), probabilist_derivative]
    simp only [map_sub, map_mul, aeval_X, map_add, map_natCast, map_one]
    have hpow : Real.sqrt 2 ^ (n + 1 + 1) = Real.sqrt 2 ^ n * 2 := by
      rw [pow_succ, pow_succ, mul_assoc, ← pow_two, htwo]
    rw [hpow, pow_succ]
    ring

private theorem physicist_norm_factor (n : ℕ) :
    C112.Hermite.normFactor n =
      Real.sqrt 2 ^ n * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
  have hpow : (Real.sqrt 2 ^ n) ^ 2 = (2 : ℝ) ^ n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold C112.Hermite.normFactor
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ n), mul_assoc,
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]
  rw [← hpow, Real.sqrt_sq (by positivity)]

/-- The normalization factor for the scaled Hermite oscillator orbital. -/
def hermiteNormalization (ω : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt ω) / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)

/-- The normalized probabilists' orbital at positive frequency `ω`. -/
def normalizedHermiteOrbital (ω : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  hermiteNormalization ω n * hermiteOrbital ω n x

/-- A positive-frequency orbital is the unit-frequency orbital under the
norm-preserving spatial dilation. -/
theorem normalizedHermiteOrbital_scale (ω : ℝ) (hω : 0 < ω) (n : ℕ) (x : ℝ) :
    normalizedHermiteOrbital ω n x =
      Real.sqrt (Real.sqrt ω) * C112.Hermite.mode n (Real.sqrt ω * x) := by
  have harg : Real.sqrt 2 * (Real.sqrt ω * x) = Real.sqrt (2 * ω) * x := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  have hexp : -(1 : ℝ) * (Real.sqrt ω * x) ^ 2 / 2 = -ω / 2 * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hω.le]
    ring
  have hpow : Real.sqrt 2 ^ n ≠ 0 := by positivity
  have hn : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 := by positivity
  rw [normalizedHermiteOrbital, hermiteNormalization, C112.Hermite.mode, C112.Hermite.raw,
    C112.Hermite.polynomialGaussian, physicist_eval, physicist_norm_factor, harg, hexp]
  change (Real.sqrt (Real.sqrt ω) / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
      (aeval (Real.sqrt (2 * ω) * x) (hermite n) * Real.exp (-ω / 2 * x ^ 2)) = _
  field_simp

theorem normalizedHermiteOrbital_memLp (ω : ℝ) (hω : 0 < ω) (n : ℕ) :
    MemLp (normalizedHermiteOrbital ω n) 2 volume :=
  (hermiteOrbital_form_memLp ω hω n).1.const_mul (hermiteNormalization ω n)

/-- The real Lebesgue `L²` class of the literal normalized scalar orbital. -/
def normalizedHermiteLp (ω : ℝ) (hω : 0 < ω) (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (normalizedHermiteOrbital_memLp ω hω n).toLp _

theorem normalizedHermiteLp_ae (ω : ℝ) (hω : 0 < ω) (n : ℕ) :
    normalizedHermiteLp ω hω n =ᵐ[volume] normalizedHermiteOrbital ω n :=
  (normalizedHermiteOrbital_memLp ω hω n).coeFn_toLp

theorem normalizedHermiteLp_inner (ω : ℝ) (hω : 0 < ω) (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪normalizedHermiteLp ω hω n, f⟫_ℝ =
      ∫ x, normalizedHermiteOrbital ω n x * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [normalizedHermiteLp_ae ω hω n] with x hx
  rw [Real.inner_apply, hx]

theorem normalizedHermiteLp_orthonormal (ω : ℝ) (hω : 0 < ω) :
    Orthonormal ℝ (normalizedHermiteLp ω hω) := by
  let s := Real.sqrt ω
  have hs : 0 < s := Real.sqrt_pos.2 hω
  rw [orthonormal_iff_ite]
  intro n m
  have hinner : ⟪normalizedHermiteLp ω hω n, normalizedHermiteLp ω hω m⟫_ℝ =
      ∫ x, normalizedHermiteOrbital ω n x * normalizedHermiteOrbital ω m x := by
    rw [normalizedHermiteLp_inner]
    apply integral_congr_ae
    filter_upwards [normalizedHermiteLp_ae ω hω m] with x hx
    rw [hx]
  have hfactor (x : ℝ) :
      normalizedHermiteOrbital ω n x * normalizedHermiteOrbital ω m x =
        s * (C112.Hermite.mode n (s * x) * C112.Hermite.mode m (s * x)) := by
    rw [normalizedHermiteOrbital_scale ω hω, normalizedHermiteOrbital_scale ω hω]
    change (Real.sqrt s * C112.Hermite.mode n (s * x)) *
      (Real.sqrt s * C112.Hermite.mode m (s * x)) = _
    rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt hs.le]
  rw [hinner]
  simp_rw [hfactor]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun x => C112.Hermite.mode n x * C112.Hermite.mode m x) s,
    abs_of_pos (inv_pos.2 hs), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  by_cases he : n = m
  · subst m
    simpa only [ite_true, ← pow_two] using C112.Hermite.mode_normalized n
  · simpa only [he, ite_false] using C112.Hermite.mode_orthogonal he

private theorem memLp_dilation {f : ℝ → ℝ} (hf : MemLp f 2 volume) {s : ℝ} (hs : s ≠ 0) :
    MemLp (fun x => f (s * x)) 2 volume := by
  have hm : MemLp f 2 (Measure.map (s * ·) volume) := by
    rw [Real.map_volume_mul_left hs]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff hm.aestronglyMeasurable (measurable_const_mul s).aemeasurable).1 hm

/-- No nonzero real `L²` function is orthogonal to all the positive-frequency
literal modes. The only complexification is the cast of a dilated real function. -/
theorem normalizedHermiteLp_orthogonal_eq_zero (ω : ℝ) (hω : 0 < ω)
    (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : ∀ n, ⟪normalizedHermiteLp ω hω n, f⟫_ℝ = 0) : f = 0 := by
  let s := Real.sqrt ω
  have hs : 0 < s := Real.sqrt_pos.2 hω
  have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hmem : MemLp (fun x : ℝ => (f (s⁻¹ * x) : ℂ)) 2 volume :=
    (memLp_dilation (Lp.memLp f) (inv_ne_zero hs.ne')).ofReal
  let F : C112.Hermite.Wave := hmem.toLp _
  have hF : F =ᵐ[volume] fun x => (f (s⁻¹ * x) : ℂ) := hmem.coeFn_toLp
  have hin (n : ℕ) : ⟪C112.Hermite.orbital n, F⟫_ℂ =
      ((∫ x, C112.Hermite.mode n x * f (s⁻¹ * x) : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [C112.Hermite.orbital_coe_ae n, hF] with x hn hx
    rw [hn, hx]
    simp [RCLike.inner_apply, mul_comm]
  have hscaled (n : ℕ) : (∫ x, C112.Hermite.mode n (s * x) * f x) =
      s⁻¹ * ∫ x, C112.Hermite.mode n x * f (s⁻¹ * x) := by
    calc
      (∫ x, C112.Hermite.mode n (s * x) * f x)
          = ∫ x, (fun y => C112.Hermite.mode n y * f (s⁻¹ * y)) (s * x) := by
              apply integral_congr_ae
              filter_upwards [] with x
              rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      _ = _ := by
        simpa only [abs_of_pos (inv_pos.2 hs), smul_eq_mul] using
          Measure.integral_comp_mul_left (fun y => C112.Hermite.mode n y * f (s⁻¹ * y)) s
  have hzero (n : ℕ) : ⟪C112.Hermite.orbital n, F⟫_ℂ = 0 := by
    have h := hf n
    rw [normalizedHermiteLp_inner] at h
    simp_rw [normalizedHermiteOrbital_scale ω hω n, mul_assoc] at h
    change (∫ x, Real.sqrt s * (C112.Hermite.mode n (s * x) * f x)) = 0 at h
    rw [integral_const_mul, hscaled, ← mul_assoc] at h
    rw [hin, (mul_eq_zero.mp h).resolve_left (mul_ne_zero hss (inv_ne_zero
        hs.ne')), Complex.ofReal_zero]
  have hFzero : F = 0 := C112.Hermite.actualHermite_orthogonal_eq_zero F hzero
  have hzero_ae : (fun x : ℝ => (f (s⁻¹ * x) : ℂ)) =ᵐ[volume] (0 : ℝ → ℂ) := by
    rw [hFzero] at hF
    exact hF.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)))
  have hq : QuasiMeasurePreserving (s * ·) (volume : Measure ℝ) volume := by
    refine ⟨(measurable_const_mul s).aemeasurable, ?_⟩
    rw [Real.map_volume_mul_left hs.ne']
    exact Measure.smul_absolutelyContinuous
  have hback := hq.ae_eq_comp hzero_ae
  apply Lp.ext
  filter_upwards [hback, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure ℝ))] with x hx h0
  change (f (s⁻¹ * (s * x)) : ℂ) = 0 at hx
  rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at hx
  rw [h0]
  exact Complex.ofReal_eq_zero.mp hx

theorem normalizedHermiteLp_orthogonalComplement_eq_bot (ω : ℝ) (hω : 0 < ω) :
    (Submodule.span ℝ (Set.range (normalizedHermiteLp ω hω))).orthogonal = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  apply normalizedHermiteLp_orthogonal_eq_zero ω hω f
  intro n
  exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨n, rfl⟩)

/-- A complete real Hilbert basis at every positive oscillator frequency. -/
def normalizedHermiteBasis (ω : ℝ) (hω : 0 < ω) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (normalizedHermiteLp_orthonormal ω hω)
    (normalizedHermiteLp_orthogonalComplement_eq_bot ω hω)

@[simp] theorem normalizedHermiteBasis_apply (ω : ℝ) (hω : 0 < ω) (n : ℕ) :
    normalizedHermiteBasis ω hω n = normalizedHermiteLp ω hω n := by
  rw [normalizedHermiteBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]


end C187.PassB
