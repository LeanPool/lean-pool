/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.DTFourierTransform
public import LeanPool.SignalProcessingLib.Signals.CTFourierProperties
public import LeanPool.SignalProcessingLib.Signals.Symmetry
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Properties of the Discrete-Time Fourier Transform (Oppenheim §§ 5.3–5.5, Table 5.1)

This module formalizes linearity, time shift, frequency modulation, cosine
amplitude modulation, time reversal, time expansion (upsampling), conjugation
and real/even/odd symmetries, first difference, frequency differentiation,
convolution–multiplication duality, and pointwise multiplication–periodic
frequency convolution duality for the discrete-time Fourier transform.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace SignalProcessingLib

/-! ## Linearity, Shifts, Expansion, and Symmetries -/

/-- Linearity (additivity) of the discrete-time Fourier transform for `ℓ¹`
sequences. -/
theorem dtFourierTransform_add {x y : DTSignal ℂ}
    (hx : Summable (fun n : ℤ => ‖x n‖)) (hy : Summable (fun n : ℤ => ‖y n‖)) (Ω : ℝ) :
    dtFourierTransform (fun n => x n + y n) Ω =
      dtFourierTransform x Ω + dtFourierTransform y Ω := by
  have hx' : Summable (fun n : ℤ => x n * star (dtTone Ω n)) :=
    Summable.of_norm_bounded (g := fun n => ‖x n‖) hx fun n => by
      rw [norm_mul, norm_star, dtTone_norm, mul_one]
  have hy' : Summable (fun n : ℤ => y n * star (dtTone Ω n)) :=
    Summable.of_norm_bounded (g := fun n => ‖y n‖) hy fun n => by
      rw [norm_mul, norm_star, dtTone_norm, mul_one]
  unfold dtFourierTransform
  have hrew : (fun n : ℤ => (x n + y n) * star (dtTone Ω n)) =
      fun n => x n * star (dtTone Ω n) + y n * star (dtTone Ω n) := by
    ext n; ring
  rw [hrew, hx'.tsum_add hy']

/-- Linearity (scalar multiplication) of the discrete-time Fourier transform. -/
theorem dtFourierTransform_smul (c : ℂ) (x : DTSignal ℂ) (Ω : ℝ) :
    dtFourierTransform (fun n => c * x n) Ω = c * dtFourierTransform x Ω := by
  unfold dtFourierTransform
  have hrew : (fun n : ℤ => (c * x n) * star (dtTone Ω n)) =
      fun n => c * (x n * star (dtTone Ω n)) := by
    ext n; ring
  rw [hrew, tsum_mul_left]

/-- Linearity (subtraction) of the discrete-time Fourier transform for `ℓ¹`
sequences. -/
theorem dtFourierTransform_sub {x y : DTSignal ℂ}
    (hx : Summable (fun n : ℤ => ‖x n‖)) (hy : Summable (fun n : ℤ => ‖y n‖)) (Ω : ℝ) :
    dtFourierTransform (fun n => x n - y n) Ω =
      dtFourierTransform x Ω - dtFourierTransform y Ω := by
  have hy_neg : Summable (fun n : ℤ => ‖(-1 : ℂ) * y n‖) := by
    simpa [norm_mul] using hy.mul_left ‖(-1 : ℂ)‖
  have hrew : (fun n : ℤ => x n - y n) = fun n => x n + (-1 : ℂ) * y n := by
    ext n; ring
  rw [hrew, dtFourierTransform_add hx hy_neg Ω, dtFourierTransform_smul]
  ring

/-- Linearity of `dtFourierTransform` over a finite sum of `ℓ¹` sequences. -/
theorem dtFourierTransform_finset_sum {ι : Type*} (s : Finset ι) (F : ι → DTSignal ℂ)
    (hF : ∀ i ∈ s, Summable (fun n : ℤ => ‖F i n‖)) (Ω : ℝ) :
    dtFourierTransform (fun n => ∑ i ∈ s, F i n) Ω =
      ∑ i ∈ s, dtFourierTransform (F i) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [dtFourierTransform]
  | @insert a s has ih =>
    have ha : Summable (fun n : ℤ => ‖F a n‖) := hF a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, Summable (fun n : ℤ => ‖F i n‖) :=
      fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum_norm : Summable (fun n : ℤ => ‖∑ i ∈ s, F i n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => norm_sum_le s (fun i => F i n)) ?_
      exact summable_sum fun i hi => hs i hi
    have hrew : (fun n : ℤ => ∑ i ∈ insert a s, F i n) =
        fun n => F a n + ∑ i ∈ s, F i n := by
      ext n
      exact Finset.sum_insert has
    rw [hrew, dtFourierTransform_add ha hsum_norm Ω, ih hs, Finset.sum_insert has]

/-- Time-shift property (Table 5.1): delaying `x` by `n₀` multiplies
`X(e^{jΩ})` by `e^{-j Ω n₀}`. -/
theorem dtFourierTransform_shift {x : DTSignal ℂ} (hx : Summable (fun n : ℤ => ‖x n‖))
    (n₀ : ℤ) (Ω : ℝ) :
    dtFourierTransform (shift n₀ x) Ω = dtTone (-Ω) n₀ * dtFourierTransform x Ω :=
  dtFreqResponse_shift hx n₀ Ω

/-- Frequency-shift (complex modulation) property (Table 5.1):
`dtFourierTransform (fun n => dtTone Ω₀ n * x n) Ω = dtFourierTransform x (Ω - Ω₀)`. -/
theorem dtFourierTransform_modulate (x : DTSignal ℂ) (Ω₀ Ω : ℝ) :
    dtFourierTransform (fun n => dtTone Ω₀ n * x n) Ω = dtFourierTransform x (Ω - Ω₀) := by
  unfold dtFourierTransform
  congr 1
  ext n
  have hsplit : dtTone Ω₀ n * star (dtTone Ω n) = star (dtTone (Ω - Ω₀) n) := by
    rw [dtTone, dtTone, dtTone, conj_ctTone, conj_ctTone]
    simp only [ctTone, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc dtTone Ω₀ n * x n * star (dtTone Ω n)
      = x n * (dtTone Ω₀ n * star (dtTone Ω n)) := by ring
    _ = x n * star (dtTone (Ω - Ω₀) n) := by rw [hsplit]

/-- Cosine amplitude-modulation property (Table 5.1):
`x[n] cos(Ω₀ n) ↔ ½ (X(e^{j(Ω - Ω₀)}) + X(e^{j(Ω + Ω₀)}))`. -/
theorem dtFourierTransform_cos_modulate {x : DTSignal ℂ}
    (hx : Summable (fun n : ℤ => ‖x n‖)) (Ω₀ Ω : ℝ) :
    dtFourierTransform (fun n => x n * ((Real.cos (Ω₀ * (n : ℝ)) : ℝ) : ℂ)) Ω =
      (1 / 2 : ℂ) * (dtFourierTransform x (Ω - Ω₀) + dtFourierTransform x (Ω + Ω₀)) := by
  have hrew : (fun n : ℤ => x n * ((Real.cos (Ω₀ * (n : ℝ)) : ℝ) : ℂ)) =
      fun n => (1 / 2 : ℂ) * (dtTone Ω₀ n * x n) + (1 / 2 : ℂ) * (dtTone (-Ω₀) n * x n) := by
    ext n
    have hcos : ((Real.cos (Ω₀ * (n : ℝ)) : ℝ) : ℂ) = Complex.cos (Ω₀ * (n : ℝ)) := by simp
    rw [hcos, Complex.cos]
    simp only [dtTone, ctTone]
    push_cast
    ring_nf
  have h1 : Summable (fun n : ℤ => ‖(1 / 2 : ℂ) * (dtTone Ω₀ n * x n)‖) := by
    simpa [norm_mul, dtTone_norm] using hx.mul_left ‖(1 / 2 : ℂ)‖
  have h2 : Summable (fun n : ℤ => ‖(1 / 2 : ℂ) * (dtTone (-Ω₀) n * x n)‖) := by
    simpa [norm_mul, dtTone_norm] using hx.mul_left ‖(1 / 2 : ℂ)‖
  rw [hrew, dtFourierTransform_add h1 h2 Ω, dtFourierTransform_smul, dtFourierTransform_smul,
    dtFourierTransform_modulate, dtFourierTransform_modulate]
  ring_nf

/-- Time-reversal property (Table 5.1):
`dtFourierTransform (reflect x) Ω = dtFourierTransform x (-Ω)`. -/
theorem dtFourierTransform_reflect (x : DTSignal ℂ) (Ω : ℝ) :
    dtFourierTransform (reflect x) Ω = dtFourierTransform x (-Ω) := by
  unfold dtFourierTransform reflect
  have hrew : (fun n : ℤ => x (-n) * star (dtTone Ω n)) =
      fun n => (fun m : ℤ => x m * star (dtTone (-Ω) m)) (-n) := by
    ext n
    congr 1
    rw [dtTone, dtTone, conj_ctTone, conj_ctTone]
    simp only [ctTone]
    congr 1; push_cast; ring
  rw [hrew]
  exact (Equiv.neg ℤ).tsum_eq (fun m => x m * star (dtTone (-Ω) m))

/-- Discrete-time expansion (upsampling by factor `k`, Oppenheim § 5.3.7):
inserts `k - 1` zeros between consecutive samples of `x`. -/
def dtTimeExpand (k : ℕ) (x : DTSignal ℂ) : DTSignal ℂ :=
  fun n => if (k : ℤ) ∣ n then x (n / (k : ℤ)) else 0

/-- Time-expansion property (Oppenheim § 5.3.7, Table 5.1): for `0 < k`,
upsampling `x` by factor `k` compresses the DTFT by `k`: `X(e^{j k Ω})`. -/
theorem dtFourierTransform_timeExpand {k : ℕ} (hk : 0 < k) {x : DTSignal ℂ}
    (_hx : Summable (fun n : ℤ => ‖x n‖)) (Ω : ℝ) :
    dtFourierTransform (dtTimeExpand k x) Ω = dtFourierTransform x ((k : ℝ) * Ω) := by
  have hkZ : (k : ℤ) ≠ 0 := by omega
  unfold dtFourierTransform
  refine tsum_eq_tsum_of_ne_zero_bij (fun m => (k : ℤ) * m.val) ?_ ?_ ?_
  · intro m₁ m₂ h
    exact Subtype.ext (mul_left_cancel₀ hkZ h)
  · intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    by_cases hd : (k : ℤ) ∣ n
    · have hm : x (n / (k : ℤ)) * star (dtTone ((k : ℝ) * Ω) (n / (k : ℤ))) ≠ 0 := by
        intro h0
        apply hn
        have hx0 : x (n / (k : ℤ)) = 0 := by
          rcases mul_eq_zero.mp h0 with hzero | htone
          · exact hzero
          · exfalso
            have hn1 : ‖star (dtTone ((k : ℝ) * Ω) (n / (k : ℤ)))‖ = 0 := by rw [htone, norm_zero]
            rw [norm_star, dtTone_norm] at hn1
            norm_num at hn1
        simp [dtTimeExpand, hd, hx0]
      refine ⟨⟨n / (k : ℤ), by simpa [Function.mem_support] using hm⟩, Int.mul_ediv_cancel' hd⟩
    · exfalso
      apply hn
      simp [dtTimeExpand, hd]
  · intro m
    simp only [dtTimeExpand, dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left _ hkZ]
    congr 1
    rw [dtTone, dtTone, conj_ctTone, conj_ctTone]
    simp only [ctTone]
    congr 1; push_cast; ring

/-- Conjugation property (Table 5.1):
`dtFourierTransform (fun n => star (x n)) Ω = star (dtFourierTransform x (-Ω))`. -/
theorem dtFourierTransform_conj (x : DTSignal ℂ) (Ω : ℝ) :
    dtFourierTransform (fun n => star (x n)) Ω = star (dtFourierTransform x (-Ω)) := by
  have heq : (fun n : ℤ => star (x n) * star (dtTone Ω n)) =
      fun n => star (x n * star (dtTone (-Ω) n)) := by
    ext n
    rw [star_mul, star_star, dtTone, dtTone, conj_ctTone, mul_comm]
  unfold dtFourierTransform
  rw [heq, tsum_star]

/-- Real-valued sequences have conjugate-symmetric DTFTs:
`star (X(e^{-jΩ})) = X(e^{jΩ})`. -/
theorem dtFourierTransform_real_conj_symm {x : DTSignal ℂ} (hx : ∀ n, star (x n) = x n)
    (Ω : ℝ) :
    star (dtFourierTransform x (-Ω)) = dtFourierTransform x Ω := by
  have h := (dtFreqResponse_neg_of_real hx (-Ω)).symm
  simpa [dtFourierTransform, dtFreqResponse, neg_neg] using h

/-- Even sequences have even DTFTs: `X(e^{-jΩ}) = X(e^{jΩ})`. -/
theorem dtFourierTransform_even {x : DTSignal ℂ} (heven : Function.Even x) (Ω : ℝ) :
    dtFourierTransform x (-Ω) = dtFourierTransform x Ω := by
  rw [← dtFourierTransform_reflect x Ω]
  congr 1
  exact funext fun n => heven n

/-- Odd sequences have odd DTFTs: `X(e^{-jΩ}) = -X(e^{jΩ})`. -/
theorem dtFourierTransform_odd {x : DTSignal ℂ} (hodd : Function.Odd x) (Ω : ℝ) :
    dtFourierTransform x (-Ω) = -dtFourierTransform x Ω := by
  have href : reflect x = fun n => (-1 : ℂ) * x n :=
    funext fun n => by simp [reflect, hodd n]
  rw [← dtFourierTransform_reflect x Ω, href, dtFourierTransform_smul]
  ring

/-- Real even sequences have purely real DTFTs. -/
theorem dtFourierTransform_real_even_im {x : DTSignal ℂ}
    (hreal : ∀ n, star (x n) = x n) (heven : Function.Even x) (Ω : ℝ) :
    (dtFourierTransform x Ω).im = 0 := by
  have hsym := dtFourierTransform_real_conj_symm hreal Ω
  rw [dtFourierTransform_even heven Ω, Complex.star_def, Complex.conj_eq_iff_im] at hsym
  exact hsym

/-- Real odd sequences have purely imaginary DTFTs. -/
theorem dtFourierTransform_real_odd_re {x : DTSignal ℂ}
    (hreal : ∀ n, star (x n) = x n) (hodd : Function.Odd x) (Ω : ℝ) :
    (dtFourierTransform x Ω).re = 0 := by
  have hsym := dtFourierTransform_real_conj_symm hreal Ω
  rw [dtFourierTransform_odd hodd Ω, Complex.star_def] at hsym
  have hre := congrArg Complex.re hsym
  simp only [Complex.neg_re, Complex.conj_re] at hre
  linarith

/-! ## First Difference and Frequency Differentiation (§§ 5.3.5, 5.3.8) -/

/-- First-difference property (Oppenheim § 5.3.5, Table 5.1):
`x[n] - x[n - 1] ↔ (1 - e^{-jΩ}) X(e^{jΩ})`. -/
theorem dtFourierTransform_firstDiff {x : DTSignal ℂ} (hx : Summable (fun n : ℤ => ‖x n‖))
    (Ω : ℝ) :
    dtFourierTransform (fun n => x n - x (n - 1)) Ω =
      (1 - dtTone (-Ω) 1) * dtFourierTransform x Ω := by
  have hshift_norm : Summable (fun n : ℤ => ‖shift (1 : ℤ) x n‖) := by
    change Summable (fun n : ℤ => ‖x (n - 1)‖)
    exact (Equiv.subRight (1 : ℤ)).summable_iff.mpr hx
  have hrew : (fun n : ℤ => x n - x (n - 1)) = fun n => x n - shift 1 x n := rfl
  rw [hrew, dtFourierTransform_sub hx hshift_norm Ω, dtFourierTransform_shift hx 1 Ω]
  ring

private lemma sites_sum_dtFourier {y : DTSignal ℂ} (N : ℕ) (Ω : ℝ) :
    (∑ n ∈ sites N, y n * star (dtTone Ω n)) =
      ctFourierPartialSum (2 * Real.pi) (fun k => y (-k)) N Ω := by
  unfold ctFourierPartialSum
  refine Finset.sum_bij (fun n _ => -n) (fun n hn => ?_) (fun n₁ _ n₂ _ h => neg_inj.mp h)
    (fun k hk => ⟨-k, ?_, neg_neg k⟩) (fun n _ => ?_)
  · simp only [sites, Finset.mem_Icc] at hn ⊢
    omega
  · simp only [sites, Finset.mem_Icc] at hk ⊢
    omega
  · dsimp only
    rw [ctFundamentalFreq_two_pi, mul_one, neg_neg, dtTone, conj_ctTone, Int.cast_neg]
    congr 1
    simp only [ctTone]
    congr 1; push_cast; ring

private lemma hasDerivAt_star_dtTone (n : ℤ) (Ω : ℝ) :
    HasDerivAt (fun u : ℝ => star (dtTone u n))
      ((-Complex.I * (n : ℂ)) * star (dtTone Ω n)) Ω := by
  have hlin : HasDerivAt (fun u : ℝ => (((-u * (n : ℝ) : ℝ) : ℂ) * Complex.I))
      ((-Complex.I * (n : ℂ))) Ω := by
    have hr : HasDerivAt (fun u : ℝ => -u * (n : ℝ)) (-(n : ℝ)) Ω := by
      simpa using ((hasDerivAt_id' Ω).neg).mul_const (n : ℝ)
    have hc : HasDerivAt (fun u : ℝ => ((-u * (n : ℝ) : ℝ) : ℂ)) (-(n : ℂ)) Ω := by
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasFDerivAt (x := -Ω * (n : ℝ))).comp_hasDerivAt Ω hr
    convert hc.mul_const Complex.I using 1
    ring
  have hcexp := hlin.cexp
  have hfun : (fun u : ℝ => Complex.exp (((-u * (n : ℝ) : ℝ) : ℂ) * Complex.I)) =
      fun u => star (dtTone u n) := by
    ext u
    rw [dtTone, conj_ctTone, ctTone]
  rw [hfun] at hcexp
  convert hcexp using 1
  rw [dtTone, conj_ctTone, ctTone]
  push_cast
  ring

/-- Frequency-differentiation property (Oppenheim § 5.3.8, Table 5.1): if `x`
and `n x[n]` belong to `ℓ¹`, then `X(e^{jΩ})` is differentiable everywhere with
derivative `dtFourierTransform (fun n => (-j n) * x[n]) Ω`. -/
theorem hasDerivAt_dtFourierTransform {x : DTSignal ℂ}
    (hx : Summable (fun n : ℤ => ‖x n‖))
    (hnx : Summable (fun n : ℤ => ‖(n : ℝ)‖ * ‖x n‖)) (Ω : ℝ) :
    HasDerivAt (dtFourierTransform x)
      (dtFourierTransform (fun n => (-Complex.I * (n : ℂ)) * x n) Ω) Ω := by
  let y : DTSignal ℂ := fun n => (-Complex.I * (n : ℂ)) * x n
  have hy : Summable (fun n : ℤ => ‖y n‖) := by
    refine hnx.congr fun n => ?_
    simp only [y, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast]
    rfl
  have hya : Summable (fun k : ℤ => ‖y (-k)‖) := (Equiv.neg ℤ).summable_iff.mpr hy
  have hunif : TendstoUniformly (fun N : ℕ => fun u : ℝ => ∑ n ∈ sites N, y n * star (dtTone u n))
      (dtFourierTransform y) atTop := by
    have hfun : (fun N : ℕ => fun u : ℝ => ∑ n ∈ sites N, y n * star (dtTone u n)) =
        fun N => ctFourierPartialSum (2 * Real.pi) (fun k => y (-k)) N := by
      ext N u
      exact sites_sum_dtFourier N u
    rw [hfun]
    exact tendstoUniformly_ctFourierPartialSum hya (hasCTFourierSeries_dtFourierTransform hy)
  have hderiv : ∀ N : ℕ, ∀ u : ℝ,
      HasDerivAt (fun v : ℝ => ∑ n ∈ sites N, x n * star (dtTone v n))
        (∑ n ∈ sites N, y n * star (dtTone u n)) u := by
    intro N u
    have hsum : HasDerivAt (∑ n ∈ sites N, fun v : ℝ => x n * star (dtTone v n))
        (∑ n ∈ sites N, x n * ((-Complex.I * (n : ℂ)) * star (dtTone u n))) u :=
      HasDerivAt.sum fun n (_ : n ∈ sites N) => (hasDerivAt_star_dtTone n u).const_mul (x n)
    have hfun_eq : (∑ n ∈ sites N, fun v : ℝ => x n * star (dtTone v n)) =
        fun v => ∑ n ∈ sites N, x n * star (dtTone v n) :=
      funext fun v => Finset.sum_apply v (sites N) _
    rw [hfun_eq] at hsum
    convert hsum using 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [y]
    ring
  have hpt : ∀ u : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ sites N, x n * star (dtTone u n)) atTop
        (𝓝 (dtFourierTransform x u)) := by
    intro u
    have hfun : (fun N : ℕ => ∑ n ∈ sites N, x n * star (dtTone u n)) =
        fun N => ctFourierPartialSum (2 * Real.pi) (fun k => x (-k)) N u := by
      ext N
      exact sites_sum_dtFourier N u
    rw [hfun]
    exact hasCTFourierSeries_tendsto_partialSum (hasCTFourierSeries_dtFourierTransform hx) u
  exact hasDerivAt_of_tendstoUniformly hunif (Filter.Eventually.of_forall hderiv) hpt Ω

/-! ## Convolution and Multiplication Duality (§§ 5.4–5.5) -/

/-- Convolution property (Oppenheim § 5.4, eq. 5.36):
`dtFourierTransform (dtConv x h) Ω = dtFourierTransform x Ω * dtFourierTransform h Ω`. -/
theorem dtFourierTransform_dtConv {x h : DTSignal ℂ}
    (hx : Summable (fun n : ℤ => ‖x n‖)) (hh : Summable (fun n : ℤ => ‖h n‖)) (Ω : ℝ) :
    dtFourierTransform (dtConv x h) Ω =
      dtFourierTransform x Ω * dtFourierTransform h Ω :=
  dtFreqResponse_dtConv hx hh Ω

/-- Multiplication (periodic frequency convolution) property (Oppenheim § 5.5,
eq. 5.47): for `ℓ¹` sequences `x` and `y`,
`dtFourierTransform (fun n => x n * y n) Ω = (1 / 2π) * ctPeriodicConv (2π) X Y Ω`. -/
theorem dtFourierTransform_mul {x y : DTSignal ℂ}
    (hx : Summable (fun n : ℤ => ‖x n‖)) (hy : Summable (fun n : ℤ => ‖y n‖)) (Ω : ℝ) :
    dtFourierTransform (fun n => x n * y n) Ω =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ctPeriodicConv (2 * Real.pi) (dtFourierTransform x) (dtFourierTransform y) Ω := by
  have hy_neg : Summable (fun k : ℤ => ‖y (-k)‖) := (Equiv.neg ℤ).summable_iff.mpr hy
  have hser_y := hasCTFourierSeries_dtFourierTransform hy
  let P : ℕ → ℝ → ℂ := fun N θ => ctFourierPartialSum (2 * Real.pi) (fun k => y (-k)) N (Ω - θ)
  have hx_cont : Continuous (dtFourierTransform x) := dtFourierTransform_continuous hx
  have hlim1 :
      Tendsto
        (fun N : ℕ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), dtFourierTransform x θ * P N θ)
        atTop
        (𝓝 (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ctPeriodicConv (2 * Real.pi) (dtFourierTransform x) (dtFourierTransform y) Ω)) := by
    unfold ctPeriodicConv
    simp_rw [intervalIntegral.integral_of_le (mul_nonneg zero_le_two Real.pi_pos.le)]
    refine tendsto_const_nhds.mul ?_
    have hint : Integrable
        (fun _ => (∑' n : ℤ, ‖x n‖) * (∑' m : ℤ, ‖y m‖))
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      integrableOn_const (C := (∑' n : ℤ, ‖x n‖) * (∑' m : ℤ, ‖y m‖))
        (hs := by simp [ENNReal.mul_eq_top])
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => (∑' n : ℤ, ‖x n‖) * (∑' m : ℤ, ‖y m‖)) ?_ hint ?_ ?_
    · intro N
      have hc : Continuous (fun θ => dtFourierTransform x θ * P N θ) :=
        hx_cont.mul ((continuous_finset_sum_ctTone (sites N) (fun k => y (-k))
          (2 * Real.pi)).comp (continuous_const.sub continuous_id))
      exact hc.aestronglyMeasurable
    · intro N
      refine ae_of_all _ fun θ => ?_
      rw [norm_mul]
      refine mul_le_mul (dtFourierTransform_norm_le hx θ) ?_ (norm_nonneg _)
        (tsum_nonneg fun _ => norm_nonneg _)
      dsimp only [P, ctFourierPartialSum]
      refine (norm_sum_le (sites N) _).trans ?_
      have hterm : (∑ k ∈ sites N, ‖y (-k) * ctTone ((k : ℝ) * ctFundamentalFreq (2 * Real.pi))
          (Ω - θ)‖) = ∑ k ∈ sites N, ‖y (-k)‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, ctTone_norm, mul_one]
      rw [hterm]
      exact hy_neg.sum_le_tsum (sites N) (fun _ _ => norm_nonneg _) |>.trans_eq
        ((Equiv.neg ℤ).tsum_eq fun n => ‖y n‖)
    · refine ae_of_all _ fun θ => ?_
      exact tendsto_const_nhds.mul (hasCTFourierSeries_tendsto_partialSum hser_y (Ω - θ))
  have hxy_norm : Summable (fun n : ℤ => ‖x n * y n‖) := by
    refine Summable.of_norm_bounded (g := fun n => (∑' m : ℤ, ‖x m‖) * ‖y n‖)
      (hy.mul_left _) ?_
    intro n
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
    exact mul_le_mul_of_nonneg_right (hx.le_tsum n fun _ _ => norm_nonneg _) (norm_nonneg _)
  have hrew :
      (fun N : ℕ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), dtFourierTransform x θ * P N θ) =
        fun N : ℕ => ∑ n ∈ sites N, (x n * y n) * star (dtTone Ω n) := by
    ext N
    have hsum_P : ∀ θ : ℝ, dtFourierTransform x θ * P N θ =
        ∑ k ∈ sites N, (y (-k) * ctTone k Ω) *
          (dtFourierTransform x θ *
            star (ctTone ((k : ℝ) * ctFundamentalFreq (2 * Real.pi)) θ)) := by
      intro θ
      dsimp only [P, ctFourierPartialSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have htone : ctTone ((k : ℝ) * ctFundamentalFreq (2 * Real.pi)) (Ω - θ) =
          ctTone k Ω * star (ctTone ((k : ℝ) * ctFundamentalFreq (2 * Real.pi)) θ) := by
        rw [ctFundamentalFreq_two_pi, mul_one, conj_ctTone]
        simp only [ctTone, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [htone]
      ring
    have hint_k : ∀ k ∈ sites N, IntervalIntegrable
        (fun θ => (y (-k) * ctTone k Ω) *
          (dtFourierTransform x θ *
            star (ctTone ((k : ℝ) * ctFundamentalFreq (2 * Real.pi)) θ)))
        volume 0 (2 * Real.pi) := by
      intro k _
      have hc : Continuous (fun θ => (y (-k) * ctTone k Ω) *
          (dtFourierTransform x θ *
            star (ctTone ((k : ℝ) * ctFundamentalFreq (2 * Real.pi)) θ))) :=
        continuous_const.mul (hx_cont.mul (continuous_star_ctTone _))
      exact hc.intervalIntegrable 0 (2 * Real.pi)
    have hfun_int :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), dtFourierTransform x θ * P N θ) =
          ∑ k ∈ sites N, (y (-k) * ctTone k Ω) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              dtFourierTransform x θ *
                star (ctTone ((k : ℝ) * ctFundamentalFreq (2 * Real.pi)) θ) := by
      calc
          (∫ θ in (0 : ℝ)..(2 * Real.pi), dtFourierTransform x θ * P N θ)
            = ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ sites N, (y (-k) * ctTone k Ω) *
                (dtFourierTransform x θ *
                  star (ctTone ((k : ℝ) * ctFundamentalFreq (2 * Real.pi)) θ)) :=
              intervalIntegral.integral_congr (fun θ _ => hsum_P θ)
        _ = ∑ k ∈ sites N, ∫ θ in (0 : ℝ)..(2 * Real.pi), (y (-k) * ctTone k Ω) *
                (dtFourierTransform x θ *
                  star (ctTone ((k : ℝ) * ctFundamentalFreq (2 * Real.pi)) θ)) :=
              intervalIntegral.integral_finsetSum hint_k
        _ = _ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              exact intervalIntegral.integral_const_mul _ _
    have htwo : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hx_neg : Summable (fun k : ℤ => ‖x (-k)‖) := (Equiv.neg ℤ).summable_iff.mpr hx
    have hcoeff : ∀ k : ℤ, ctFourierCoeff (2 * Real.pi) (dtFourierTransform x) k = x (-k) :=
      ctFourierCoeff_of_summable htwo hx_neg (hasCTFourierSeries_dtFourierTransform hx)
    rw [hfun_int, Finset.mul_sum]
    have hsum_k :
        (∑ k ∈ sites N, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((y (-k) * ctTone k Ω) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              dtFourierTransform x θ *
                star (ctTone ((k : ℝ) * ctFundamentalFreq (2 * Real.pi)) θ))) =
          ∑ k ∈ sites N, (x (-k) * y (-k)) * ctTone k Ω := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := hcoeff k
      unfold ctFourierCoeff at hk
      calc ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((y (-k) * ctTone k Ω) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                dtFourierTransform x θ *
                  star (ctTone ((k : ℝ) * ctFundamentalFreq (2 * Real.pi)) θ))
          = (y (-k) * ctTone k Ω) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                dtFourierTransform x θ *
                  star (ctTone ((k : ℝ) * ctFundamentalFreq (2 * Real.pi)) θ)) := by ring
        _ = (y (-k) * ctTone k Ω) * x (-k) := by rw [hk]
        _ = (x (-k) * y (-k)) * ctTone k Ω := by ring
    rw [hsum_k]
    refine Finset.sum_bij (fun k _ => -k) (fun k hk => by simp [sites] at hk ⊢; omega)
      (fun k₁ _ k₂ _ h => neg_inj.mp h)
      (fun n hn => ⟨-n, by simp [sites] at hn ⊢; omega, neg_neg n⟩) (fun k _ => ?_)
    rw [dtTone, conj_ctTone]
    congr 1; simp only [ctTone]; congr 1; push_cast; ring
  have hlim2 :
      Tendsto (fun N : ℕ => ∑ n ∈ sites N, (x n * y n) * star (dtTone Ω n))
        atTop (𝓝 (dtFourierTransform (fun n => x n * y n) Ω)) := by
    have hfun : (fun N : ℕ => ∑ n ∈ sites N, (x n * y n) * star (dtTone Ω n)) =
        fun N => ctFourierPartialSum (2 * Real.pi) (fun k => x (-k) * y (-k)) N Ω := by
      ext N
      exact sites_sum_dtFourier (y := fun n => x n * y n) N Ω
    rw [hfun]
    exact hasCTFourierSeries_tendsto_partialSum (hasCTFourierSeries_dtFourierTransform hxy_norm) Ω
  rw [hrew] at hlim1
  exact (tendsto_nhds_unique hlim1 hlim2).symm

end SignalProcessingLib
