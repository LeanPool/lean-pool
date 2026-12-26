/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Carlson–Beurling inequality for the Fourier transform

## Main results

* `memLp_two_fourier`, `integral_norm_sq_fourier`: Plancherel's theorem for the integral formula of
  the Fourier transform, for a function in `L¹ ∩ L²`.
* `integral_norm_fourier_le`: the `L¹` norm of the Fourier transform of `K` is at most
  `√((‖K‖₂² + σ² ‖K'‖₂²) / (2 σ))`, for every `σ > 0`;
* `sq_integral_norm_fourier_le`: the **Carlson–Beurling inequality** `‖𝓕 K‖₁² ≤ ‖K‖₂ ‖K'‖₂`,
  obtained by optimizing over `σ`. The Fourier transform uses Mathlib's convention
  `exp(-2π i x ξ)`.

## References

* A. Beurling, *Sur les intégrales de Fourier absolument convergentes et leur application à une
  transformation fonctionnelle*, Neuvième Congrès des Mathématiciens Scandinaves (Helsinki, 1938),
  1939, 345–366. This is the source for the whole-line Fourier estimate.
* F. Carlson, *Une inégalité*, Ark. Mat. Astr. Fysik 25B (1934), no. 1, 1–5.
* G. H. Hardy, *A note on two inequalities*, J. London Math. Soc. 11 (1936), 167–170,
  doi:10.1112/jlms/s1-11.3.167. Carlson and Hardy give background on the underlying inequality.
-/

@[expose] public section

open MeasureTheory Set FourierTransform
open scoped ENNReal

namespace MeasureTheory

/-- The Fourier transform of an integrable function is continuous. -/
theorem continuous_fourier_of_integrable {f : ℝ → ℂ} (h1 : Integrable f) : Continuous (𝓕 f) :=
  h1.continuous_fourier

/-- The two definitions of the Fourier transform agree on `L¹ ∩ L²`. -/
theorem coeFn_fourier_toLp {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f :=
  h1.coeFn_fourier_toLp h2

/-- **Plancherel's theorem** on `L¹ ∩ L²` gives square integrability. -/
theorem memLp_two_fourier {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    MemLp (𝓕 f) 2 :=
  h1.memLp_fourier_two h2

/-- The integral of `‖f‖²` is the square of the norm in `L²`. -/
theorem integral_norm_sq_eq_toLp {f : ℝ → ℂ} (h2 : MemLp f 2) :
    ∫ x, ‖f x‖ ^ 2 = ‖h2.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h2.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- **Plancherel's theorem** on `L¹ ∩ L²`. -/
theorem integral_norm_sq_fourier {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫ x, ‖𝓕 f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_norm_sq_eq_toLp h2, integral_norm_sq_eq_toLp (h1.memLp_fourier_two h2),
    Lp.norm_toLp, Lp.norm_toLp, h1.eLpNorm_fourier_two_eq h2]

/-- The Carlson–Beurling estimate for the Fourier transform with a parameter `σ`. -/
theorem integral_norm_fourier_le {K K' : ℝ → ℂ} (hd : ∀ x, HasDerivAt K (K' x) x)
    (h1 : Integrable K) (h2 : MemLp K 2) (h1' : Integrable K') (h2' : MemLp K' 2) {σ : ℝ}
    (hσ : 0 < σ) : Integrable (𝓕 K) ∧ ∫ x, ‖𝓕 K x‖ ≤
      √(((∫ x, ‖K x‖ ^ 2) + σ ^ 2 * ∫ x, ‖K' x‖ ^ 2) / (2 * σ)) := by
  have hK' : deriv K = K' := funext fun x => (hd x).deriv
  have e1 : ∀ x : ℝ, ‖𝓕 K' x‖ ^ 2 = (2 * Real.pi * x) ^ 2 * ‖𝓕 K x‖ ^ 2 := fun x => by
    have := congrFun (Real.fourier_deriv h1 (fun x => (hd x).differentiableAt) (hK' ▸ h1')) x
    rw [hK'] at this
    rw [this, norm_smul, mul_pow]
    congr 1
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, mul_pow, sq_abs]
  set a : ℝ := 2 * Real.pi * σ with ha
  have ha0 : 0 < a := by positivity
  have i1 := (h1.memLp_fourier_two h2).integrable_norm_pow two_ne_zero
  have i2 := (h1'.memLp_fourier_two h2').integrable_norm_pow two_ne_zero
  have w0 : ∀ x : ℝ, 0 < 1 + (a * x) ^ 2 := fun x => by positivity
  have e2 : ∀ x : ℝ, (1 + (a * x) ^ 2) * ‖𝓕 K x‖ ^ 2 = ‖𝓕 K x‖ ^ 2 + σ ^ 2 * ‖𝓕 K' x‖ ^ 2 :=
    fun x => by rw [e1, ha]; ring
  have i3 : Integrable fun x : ℝ => (1 + (a * x) ^ 2) * ‖𝓕 K x‖ ^ 2 := by
    simp only [e2]
    exact i1.add (i2.const_mul _)
  have i4 : Integrable fun x : ℝ => (1 + (a * x) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' ha0.ne'
  have v4 : ∫ x : ℝ, (1 + (a * x) ^ 2)⁻¹ = 1 / (2 * σ) := by
    rw [Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) a, integral_univ_inv_one_add_sq,
      abs_of_pos (inv_pos.2 ha0), smul_eq_mul, ha]
    have := Real.pi_pos
    field_simp
  have v3 : ∫ x : ℝ, (1 + (a * x) ^ 2) * ‖𝓕 K x‖ ^ 2 =
      (∫ x, ‖K x‖ ^ 2) + σ ^ 2 * ∫ x, ‖K' x‖ ^ 2 := by
    simp only [e2]
    rw [integral_add i1 (i2.const_mul _), integral_const_mul, integral_norm_sq_fourier h1 h2,
      integral_norm_sq_fourier h1' h2']
  let weighted : ℝ → ℝ := fun x => √(1 + (a * x) ^ 2) * ‖𝓕 K x‖
  let reciprocal : ℝ → ℝ := fun x => (√(1 + (a * x) ^ 2))⁻¹
  have weighted_sq (x : ℝ) : weighted x ^ 2 = (1 + (a * x) ^ 2) * ‖𝓕 K x‖ ^ 2 := by
    dsimp [weighted]
    rw [mul_pow, Real.sq_sqrt (w0 x).le]
  have reciprocal_sq (x : ℝ) : reciprocal x ^ 2 = (1 + (a * x) ^ 2)⁻¹ := by
    dsimp [reciprocal]
    rw [inv_pow, Real.sq_sqrt (w0 x).le]
  have weighted_mul_reciprocal (x : ℝ) : weighted x * reciprocal x = ‖𝓕 K x‖ := by
    dsimp [weighted, reciprocal]
    rw [mul_right_comm, mul_inv_cancel₀ (Real.sqrt_pos.2 (w0 x)).ne', one_mul]
  have hFourier := h1.continuous_fourier
  have hWeighted : MemLp weighted 2 volume := by
    apply (memLp_two_iff_integrable_sq (by
      unfold weighted
      fun_prop)).2
    simpa only [weighted_sq] using i3
  have hReciprocal : MemLp reciprocal 2 volume := by
    apply (memLp_two_iff_integrable_sq (by
      unfold reciprocal
      fun_prop (disch := exact (Real.sqrt_pos.2 (w0 _)).ne'))).2
    simpa only [reciprocal_sq] using i4
  refine ⟨(integrable_norm_iff hFourier.aestronglyMeasurable).1 ?_, ?_⟩
  · have : ENNReal.HolderTriple 2 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩
    simpa only [weighted_mul_reciprocal] using
      (memLp_one_iff_integrable.1 (hWeighted.fun_mul hReciprocal))
  · have htwo : (2 : ℝ).HolderConjugate 2 := by
      constructor <;> norm_num
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg htwo (f := weighted) (g := reciprocal)
      (.of_forall fun x => by unfold weighted; positivity)
      (.of_forall fun x => by unfold reciprocal; positivity)
      (by simpa using hWeighted) (by simpa using hReciprocal)
    simpa only [weighted_mul_reciprocal, Real.rpow_two, weighted_sq, reciprocal_sq,
      v3, v4, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity : 0 ≤
        (∫ x, ‖K x‖ ^ 2) + σ ^ 2 * ∫ x, ‖K' x‖ ^ 2), mul_one_div] using h

/-- The Carlson–Beurling inequality for the Fourier transform `‖𝓕 K‖₁² ≤ ‖K‖₂ ‖K'‖₂`. -/
theorem sq_integral_norm_fourier_le {K K' : ℝ → ℂ} (hd : ∀ x, HasDerivAt K (K' x) x)
    (h1 : Integrable K) (h2 : MemLp K 2) (h1' : Integrable K') (h2' : MemLp K' 2) :
    Integrable (𝓕 K) ∧
      (∫ x, ‖𝓕 K x‖) ^ 2 ≤ √(∫ x, ‖K x‖ ^ 2) * √(∫ x, ‖K' x‖ ^ 2) := by
  refine ⟨(integral_norm_fourier_le hd h1 h2 h1' h2' one_pos).1, ?_⟩
  have key : ∀ ε : ℝ, 0 < ε → (∫ x, ‖𝓕 K x‖) ^ 2 ≤
      (√(∫ x, ‖K x‖ ^ 2) + ε) * (√(∫ x, ‖K' x‖ ^ 2) + ε) := fun ε hε => by
    set a := √(∫ x, ‖K x‖ ^ 2) with ha
    set b := √(∫ x, ‖K' x‖ ^ 2) with hb
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have ea : a ^ 2 = ∫ x, ‖K x‖ ^ 2 := Real.sq_sqrt (by positivity)
    have eb : b ^ 2 = ∫ x, ‖K' x‖ ^ 2 := Real.sq_sqrt (by positivity)
    have h := (integral_norm_fourier_le hd h1 h2 h1' h2'
      (show 0 < (a + ε) / (b + ε) by positivity)).2
    rw [← ea, ← eb] at h
    refine ((Real.le_sqrt (by positivity) (by positivity)).1 h).trans ?_
    calc _ ≤ ((a + ε) ^ 2 + ((a + ε) / (b + ε)) ^ 2 * (b + ε) ^ 2) /
          (2 * ((a + ε) / (b + ε))) := by gcongr <;> linarith
      _ = (a + ε) * (b + ε) := by field_simp; ring
  have hc : Filter.Tendsto (fun ε : ℝ => (√(∫ x, ‖K x‖ ^ 2) + ε) * (√(∫ x, ‖K' x‖ ^ 2) + ε))
      (nhdsWithin 0 (Ioi 0)) (nhds (√(∫ x, ‖K x‖ ^ 2) * √(∫ x, ‖K' x‖ ^ 2))) := by
    have : Continuous fun ε : ℝ => (√(∫ x, ‖K x‖ ^ 2) + ε) * (√(∫ x, ‖K' x‖ ^ 2) + ε) := by
      fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hc (Filter.eventually_of_mem self_mem_nhdsWithin key)

end MeasureTheory
