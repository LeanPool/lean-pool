/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Carlson's inequality for the Fourier transform

## Main results

* `memLp_two_fourier`, `integral_norm_sq_fourier`: Plancherel's theorem for the integral formula of
  the Fourier transform, for a function in `L¹ ∩ L²`.
* `integral_norm_fourier_le`: the `L¹` norm of the Fourier transform of `K` is at most
  `√((‖K‖₂² + σ² ‖K'‖₂²) / (2 σ))`, for every `σ > 0`;
* `sq_integral_norm_fourier_le`: **Carlson's inequality** `‖𝓕 K‖₁² ≤ ‖K‖₂ ‖K'‖₂`, the case of the
  best `σ`. The Fourier transform is normalised with `exp(-2π i x ξ)`.

## References

* F. Carlson, *Une inégalité*, Ark. Mat. Astr. Fysik 25B (1934), no. 1, 1–5.
* G. H. Hardy, *A note on two inequalities*, J. London Math. Soc. 11 (1936), 167–170,
  doi:10.1112/jlms/s1-11.3.167.
-/

@[expose] public section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ContDiff

namespace MeasureTheory

/-- The Fourier transform of an integrable function is continuous. -/
theorem continuous_fourier_of_integrable {f : ℝ → ℂ} (h1 : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) h1

/-- The two definitions of the Fourier transform agree on `L¹ ∩ L²`. -/
theorem coeFn_fourier_toLp {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  have hc := continuous_fourier_of_integrable h1
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    hc.locallyIntegrable fun g hg hgc => ?_
  have hg1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg
  let G : 𝓢(ℝ, ℂ) := hg1.toSchwartzMap hg2
  have e0 : ∀ x, G x = (g x : ℂ) := fun x => rfl
  have e1 := congrArg (fun T => T G) (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e1
  have e2 : ∫ x, 𝓕 G x • (h2.toLp f) x = ∫ x, 𝓕 (G : ℝ → ℂ) x • f x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have e3 : ∫ x, 𝓕 (G : ℝ → ℂ) x • f x = ∫ x, G x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner G.integrable h1
  rw [e2, e3] at e1
  simpa only [e0, Complex.coe_smul] using e1.symm

/-- **Plancherel's theorem** on `L¹ ∩ L²`: membership. -/
theorem memLp_two_fourier {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    MemLp (𝓕 f) 2 := (memLp_congr_ae (coeFn_fourier_toLp h1 h2)).1 (Lp.memLp _)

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
  rw [integral_norm_sq_eq_toLp h2, integral_norm_sq_eq_toLp (memLp_two_fourier h1 h2),
    ← Lp.norm_fourier_eq (h2.toLp f)]
  congr 2
  exact Lp.ext ((memLp_two_fourier h1 h2).coeFn_toLp.trans (coeFn_fourier_toLp h1 h2).symm)

/-- **Carlson's inequality** for the Fourier transform, with a free parameter `σ`. -/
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
  have m1 := memLp_two_fourier h1 h2
  have m2 := memLp_two_fourier h1' h2'
  have i1 := m1.integrable_norm_pow two_ne_zero
  have i2 := m2.integrable_norm_pow two_ne_zero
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
  have hs : AEStronglyMeasurable (𝓕 K) volume :=
    (continuous_fourier_of_integrable h1).aestronglyMeasurable
  set A := (∫ x, ‖K x‖ ^ 2) + σ ^ 2 * ∫ x, ‖K' x‖ ^ 2 with hA
  have v3 : ∫ x : ℝ, (1 + (a * x) ^ 2) * ‖𝓕 K x‖ ^ 2 = A := by
    simp only [e2]
    rw [integral_add i1 (i2.const_mul _), integral_const_mul, integral_norm_sq_fourier h1 h2,
      integral_norm_sq_fourier h1' h2']
  have hA0 : 0 ≤ A := by positivity
  -- pointwise inequality with a parameter
  have key : ∀ l : ℝ, 0 < l → ∀ x : ℝ, ‖𝓕 K x‖ ≤
      l / 2 * (1 + (a * x) ^ 2)⁻¹ + l⁻¹ / 2 * ((1 + (a * x) ^ 2) * ‖𝓕 K x‖ ^ 2) := by
    intro l hl x
    have hw := w0 x
    have : l / 2 * (1 + (a * x) ^ 2)⁻¹ + l⁻¹ / 2 * ((1 + (a * x) ^ 2) * ‖𝓕 K x‖ ^ 2) -
        ‖𝓕 K x‖ = (l - (1 + (a * x) ^ 2) * ‖𝓕 K x‖) ^ 2 / (2 * l * (1 + (a * x) ^ 2)) := by
      field_simp; ring
    have : 0 ≤ (l - (1 + (a * x) ^ 2) * ‖𝓕 K x‖) ^ 2 / (2 * l * (1 + (a * x) ^ 2)) := by positivity
    linarith
  have hi : Integrable (𝓕 K) := by
    refine Integrable.mono' ((i4.const_mul (1 / 2)).add (i3.const_mul (1⁻¹ / 2))) hs
      (.of_forall fun x => key 1 one_pos x)
  refine ⟨hi, ?_⟩
  have key2 : ∀ l : ℝ, 0 < l → ∫ x, ‖𝓕 K x‖ ≤ l / 2 * (1 / (2 * σ)) + l⁻¹ / 2 * A := fun l hl => by
    refine (integral_mono hi.norm ((i4.const_mul (l / 2)).add (i3.const_mul (l⁻¹ / 2)))
      (key l hl)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (i4.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul,
      v4, v3]
  refine Real.le_sqrt_of_sq_le ?_
  set J := ∫ x, ‖𝓕 K x‖
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  rcases hJ.eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]; positivity
  · have := key2 (2 * σ * J) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have e : 2 * σ * J / 2 * (1 / (2 * σ)) + (2 * σ * J)⁻¹ / 2 * A = J / 2 + A / (4 * σ * J) := by
      field_simp; ring
    rw [e] at this
    have h3 : J / 2 ≤ A / (4 * σ * J) := by linarith
    rw [le_div_iff₀ (by positivity)] at h3
    linarith

/-- **Carlson's inequality** for the Fourier transform: `‖𝓕 K‖₁² ≤ ‖K‖₂ ‖K'‖₂`. -/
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
