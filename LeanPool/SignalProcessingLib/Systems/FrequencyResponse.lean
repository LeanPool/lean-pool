/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.CTFourierSeries
public import LeanPool.SignalProcessingLib.Signals.DTFourierSeries
public import LeanPool.SignalProcessingLib.Systems.CTConvolution
public import LeanPool.SignalProcessingLib.Systems.DTConvolution
public import LeanPool.SignalProcessingLib.Systems.CTLTIProperties
public import LeanPool.SignalProcessingLib.Systems.DTLTIProperties
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Frequency Response and Filtering of Periodic Signals (Oppenheim §§ 3.2, 3.8–3.10)

This module defines the continuous-time and discrete-time frequency responses
`ctFreqResponse` and `dtFreqResponse` of LTI convolution systems, proves
complex-exponential eigenfunction properties, cascade multiplication, filtering
of Fourier-represented periodic signals (with output power under Parseval), and
computes frequency responses of first-order RC/recursive filters, causal moving
averages, and first-difference highpass filters.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace SignalProcessingLib

/-! ## Definitions and Basic Properties -/

/-- Continuous-time frequency response `H(jω) = ∫_{-∞}^{∞} h(τ) e^{-jωτ} dτ`. -/
noncomputable def ctFreqResponse (h : CTSignal ℂ) (ω : ℝ) : ℂ :=
  ∫ τ : ℝ, h τ * star (ctTone ω τ)

/-- Discrete-time frequency response `H(e^{jΩ}) = ∑_{k=-∞}^{∞} h[k] e^{-jΩk}`. -/
noncomputable def dtFreqResponse (h : DTSignal ℂ) (Ω : ℝ) : ℂ :=
  ∑' k : ℤ, h k * star (dtTone Ω k)

lemma ctTone_neg_time (ω t : ℝ) : ctTone ω (-t) = star (ctTone ω t) := by
  rw [conj_ctTone]
  simp only [ctTone]
  congr 1
  push_cast
  ring

lemma dtTone_neg_time (Ω : ℝ) (n : ℤ) : dtTone Ω (-n) = star (dtTone Ω n) := by
  rw [conj_dtTone]
  simp only [dtTone, ctTone]
  congr 1
  push_cast
  ring

/-- The discrete-time frequency response is `2π`-periodic in `Ω`. -/
theorem dtFreqResponse_periodic (h : DTSignal ℂ) :
    Function.Periodic (dtFreqResponse h) (2 * Real.pi) := by
  intro Ω
  unfold dtFreqResponse
  congr 1
  ext k
  congr 1
  rw [conj_dtTone, conj_dtTone]
  simp only [dtTone, ctTone]
  have harg : (-(Ω + 2 * Real.pi) * (k : ℝ) : ℝ) * Complex.I =
      (-Ω * (k : ℝ) : ℝ) * Complex.I + (-k : ℤ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Norm bound `‖H(jω)‖ ≤ ∫ |h(τ)| dτ` for `L¹` continuous-time filters. -/
theorem ctFreqResponse_norm_le {h : CTSignal ℂ} (_hh : Integrable h) (ω : ℝ) :
    ‖ctFreqResponse h ω‖ ≤ ∫ τ : ℝ, ‖h τ‖ := by
  unfold ctFreqResponse
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  ext τ
  rw [norm_mul, norm_star, ctTone_norm, mul_one]

/-- Norm bound `‖H(e^{jΩ})‖ ≤ ∑' |h[k]|` for `ℓ¹` discrete-time filters. -/
theorem dtFreqResponse_norm_le {h : DTSignal ℂ} (hh : Summable (fun k : ℤ => ‖h k‖)) (Ω : ℝ) :
    ‖dtFreqResponse h Ω‖ ≤ ∑' k : ℤ, ‖h k‖ := by
  unfold dtFreqResponse
  have hsum : Summable (fun k : ℤ => h k * star (dtTone Ω k)) := by
    refine Summable.of_norm_bounded hh fun k => ?_
    rw [norm_mul, norm_star, dtTone_norm, mul_one]
  refine le_of_tendsto hsum.hasSum.norm ?_
  filter_upwards with s
  refine (norm_sum_le s _).trans ?_
  refine (Finset.sum_le_sum fun k _ => ?_).trans (hh.sum_le_tsum s fun _ _ => norm_nonneg _)
  rw [norm_mul, norm_star, dtTone_norm, mul_one]

/-- Hermitian symmetry for real-valued continuous-time impulse responses:
`H(-jω) = conj(H(jω))`. -/
theorem ctFreqResponse_neg_of_real {h : CTSignal ℂ} (hh : ∀ τ, star (h τ) = h τ) (ω : ℝ) :
    ctFreqResponse h (-ω) = star (ctFreqResponse h ω) := by
  unfold ctFreqResponse
  have heq : (fun τ : ℝ => h τ * star (ctTone (-ω) τ)) =
      fun τ : ℝ => star (h τ * star (ctTone ω τ)) := by
    ext τ
    rw [conj_ctTone, neg_neg, star_mul, star_star, hh τ, mul_comm]
  rw [heq]
  simp only [Complex.star_def, integral_conj]

/-- Hermitian symmetry for real-valued discrete-time impulse responses:
`H(e^{-jΩ}) = conj(H(e^{jΩ}))`. -/
theorem dtFreqResponse_neg_of_real {h : DTSignal ℂ} (hh : ∀ k, star (h k) = h k) (Ω : ℝ) :
    dtFreqResponse h (-Ω) = star (dtFreqResponse h Ω) := by
  unfold dtFreqResponse
  have heq : (fun k : ℤ => h k * star (dtTone (-Ω) k)) =
      fun k : ℤ => star (h k * star (dtTone Ω k)) := by
    ext k
    rw [conj_dtTone, neg_neg, star_mul, star_star, hh k, mul_comm]
  rw [heq]
  simp only [Complex.star_def, Complex.conj_tsum]

/-- Delaying a continuous-time impulse response by `t₀` multiplies `H(jω)`
by `e^{-jωt₀}`. -/
theorem ctFreqResponse_shift {h : CTSignal ℂ} (_hh : Integrable h) (t₀ ω : ℝ) :
    ctFreqResponse (shift t₀ h) ω = ctTone (-ω) t₀ * ctFreqResponse h ω := by
  unfold ctFreqResponse shift
  have hfact : ∀ τ : ℝ, h (τ - t₀) * star (ctTone ω τ) =
      ctTone (-ω) t₀ * (h (τ - t₀) * star (ctTone ω (τ - t₀))) := by
    intro τ
    have hsplit : ctTone ω τ = ctTone ω t₀ * ctTone ω (τ - t₀) := by
      rw [← ctTone_add]
      congr 1
      ring
    rw [hsplit, star_mul, conj_ctTone, conj_ctTone]
    ring
  simp_rw [hfact]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u => h u * star (ctTone ω u)) t₀]

/-- Delaying a discrete-time impulse response by `n₀` multiplies `H(e^{jΩ})`
by `e^{-jΩ n₀}`. -/
theorem dtFreqResponse_shift {h : DTSignal ℂ} (hh : Summable (fun k : ℤ => ‖h k‖))
    (n₀ : ℤ) (Ω : ℝ) :
    dtFreqResponse (shift n₀ h) Ω = dtTone (-Ω) n₀ * dtFreqResponse h Ω := by
  unfold dtFreqResponse shift
  have hfact : ∀ k : ℤ, h (k - n₀) * star (dtTone Ω k) =
      dtTone (-Ω) n₀ * (h (k - n₀) * star (dtTone Ω (k - n₀))) := by
    intro k
    have hsplit : dtTone Ω k = dtTone Ω n₀ * dtTone Ω (k - n₀) := by
      rw [← dtTone_add]
      congr 1
      ring
    rw [hsplit, star_mul, conj_dtTone, conj_dtTone]
    ring
  simp_rw [hfact]
  have hsum : Summable (fun u : ℤ => h u * star (dtTone Ω u)) := by
    refine Summable.of_norm_bounded hh fun u => ?_
    rw [norm_mul, norm_star, dtTone_norm, mul_one]
  have hsum_shift : Summable (fun k : ℤ => h (k - n₀) * star (dtTone Ω (k - n₀))) :=
    (Equiv.subRight n₀).summable_iff.mpr hsum
  rw [hsum_shift.tsum_mul_left]
  congr 1
  exact (Equiv.subRight n₀).tsum_eq (fun u => h u * star (dtTone Ω u))

/-! ## Cascade Convolution Multiplication -/

/-- Cascade property in discrete time: the frequency response of `dtConv h₁ h₂`
for `ℓ¹` filters equals `H₁(e^{jΩ}) · H₂(e^{jΩ})`. -/
theorem dtFreqResponse_dtConv {h₁ h₂ : DTSignal ℂ}
    (hh₁ : Summable (fun k : ℤ => ‖h₁ k‖)) (hh₂ : Summable (fun k : ℤ => ‖h₂ k‖)) (Ω : ℝ) :
    dtFreqResponse (dtConv h₁ h₂) Ω = dtFreqResponse h₁ Ω * dtFreqResponse h₂ Ω := by
  let f₁ : ℤ → ℂ := fun k => h₁ k * star (dtTone Ω k)
  let f₂ : ℤ → ℂ := fun m => h₂ m * star (dtTone Ω m)
  have hf₁ : Summable f₁ := Summable.of_norm_bounded hh₁ fun k => by
    dsimp only [f₁]
    rw [norm_mul, norm_star, dtTone_norm, mul_one]
  have hf₂ : Summable f₂ := Summable.of_norm_bounded hh₂ fun m => by
    dsimp only [f₂]
    rw [norm_mul, norm_star, dtTone_norm, mul_one]
  have hprod_norm : Summable (fun p : ℤ × ℤ => ‖f₁ p.1‖ * ‖f₂ p.2‖) := by
    refine (summable_prod_of_nonneg (f := fun p : ℤ × ℤ => ‖f₁ p.1‖ * ‖f₂ p.2‖)
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ⟨?_, ?_⟩
    · intro k
      exact hf₂.norm.mul_left ‖f₁ k‖
    · simp_rw [hf₂.norm.tsum_mul_left]
      exact hf₁.norm.mul_right (∑' m, ‖f₂ m‖)
  have hprod : Summable (fun p : ℤ × ℤ => f₁ p.1 * f₂ p.2) := by
    refine Summable.of_norm_bounded hprod_norm fun p => ?_
    exact norm_mul_le _ _
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun q => (q.2, q.1 - q.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  have hfun_eq : (fun q : ℤ × ℤ => h₁ q.2 * h₂ (q.1 - q.2) * star (dtTone Ω q.1)) ∘ e =
      fun p : ℤ × ℤ => f₁ p.1 * f₂ p.2 := by
    ext p
    simp only [Function.comp_def, e, Equiv.coe_fn_mk, add_sub_cancel_left, f₁, f₂]
    have hsplit : star (dtTone Ω (p.1 + p.2)) = star (dtTone Ω p.1) * star (dtTone Ω p.2) := by
      rw [dtTone_add, star_mul, mul_comm]
    rw [hsplit]
    ring
  have hconv_prod : Summable (fun q : ℤ × ℤ => h₁ q.2 * h₂ (q.1 - q.2) * star (dtTone Ω q.1)) :=
    e.summable_iff.mp (hfun_eq.symm ▸ hprod)
  have hcol : ∀ n : ℤ, Summable (fun k : ℤ => h₁ k * h₂ (n - k) * star (dtTone Ω n)) := by
    intro n
    have hy := (summable_dtConv_norm hh₁ hh₂).1 n
    exact hy.summable.mul_right _
  have htsum_row : ∀ n : ℤ,
      dtConv h₁ h₂ n * star (dtTone Ω n) =
        ∑' k : ℤ, h₁ k * h₂ (n - k) * star (dtTone Ω n) := by
    intro n
    have hy := (summable_dtConv_norm hh₁ hh₂).1 n
    unfold dtConv
    rw [← hy.summable.tsum_mul_right]
  unfold dtFreqResponse
  change (∑' n : ℤ, dtConv h₁ h₂ n * star (dtTone Ω n)) = (∑' k, f₁ k) * (∑' m, f₂ m)
  simp_rw [htsum_row]
  rw [← hconv_prod.tsum_prod' hcol]
  rw [← e.tsum_eq (fun q : ℤ × ℤ => h₁ q.2 * h₂ (q.1 - q.2) * star (dtTone Ω q.1))]
  change (∑' p : ℤ × ℤ,
      ((fun q : ℤ × ℤ => h₁ q.2 * h₂ (q.1 - q.2) * star (dtTone Ω q.1)) ∘ e) p) = _
  rw [hfun_eq]
  exact (hf₁.tsum_mul_tsum hf₂ hprod).symm

/-- Cascade property in continuous time: the frequency response of `ctConv h₁ h₂`
for `L¹` filters equals `H₁(jω) · H₂(jω)`. -/
theorem ctFreqResponse_ctConv {h₁ h₂ : CTSignal ℂ} (hh₁ : Integrable h₁) (hh₂ : Integrable h₂)
    (ω : ℝ) :
    ctFreqResponse (ctConv h₁ h₂) ω = ctFreqResponse h₁ ω * ctFreqResponse h₂ ω := by
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ × ℝ => h₁ z.1 * h₂ (z.2 - z.1) * star (ctTone ω z.2))
      (volume.prod volume) := by
    have h2 : AEStronglyMeasurable (fun z : ℝ × ℝ => h₂ (z.2 - z.1)) (volume.prod volume) :=
      (hh₂.aestronglyMeasurable.comp_snd).comp_quasiMeasurePreserving
        (measurePreserving_prod_sub volume volume).quasiMeasurePreserving
    have hφ : AEStronglyMeasurable (fun z : ℝ × ℝ => star (ctTone ω z.2))
        (volume.prod volume) :=
      ((continuous_star_ctTone ω).comp continuous_snd).aestronglyMeasurable
    exact (hh₁.aestronglyMeasurable.comp_fst.mul h2).mul hφ
  have hprod : Integrable
      (fun z : ℝ × ℝ => h₁ z.1 * h₂ (z.2 - z.1) * star (ctTone ω z.2))
      (volume.prod volume) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun τ => ?_, ?_⟩
    · have h2_τ : Integrable (fun t : ℝ => h₂ (t - τ)) := by
        simpa only [sub_eq_add_neg] using hh₂.comp_add_right (-τ)
      refine Integrable.mono' (h2_τ.const_mul (h₁ τ)).norm
        ((h2_τ.aestronglyMeasurable.const_mul (h₁ τ)).mul
          (continuous_star_ctTone ω).aestronglyMeasurable) ?_
      filter_upwards with t
      rw [norm_mul, norm_star, ctTone_norm, mul_one]
    · have hnorm_eq : (fun τ : ℝ => ∫ t : ℝ, ‖h₁ τ * h₂ (t - τ) * star (ctTone ω t)‖) =
          fun τ => ‖h₁ τ‖ * ∫ u : ℝ, ‖h₂ u‖ := by
        ext τ
        have hpt : (fun t : ℝ => ‖h₁ τ * h₂ (t - τ) * star (ctTone ω t)‖) =
            fun t => ‖h₁ τ‖ * ‖h₂ (t - τ)‖ := by
          ext t
          rw [norm_mul, norm_mul, norm_star, ctTone_norm, mul_one]
        rw [hpt, integral_const_mul, integral_sub_right_eq_self (fun u => ‖h₂ u‖) τ]
      rw [hnorm_eq]
      exact hh₁.norm.mul_const _
  unfold ctFreqResponse ctConv
  have hpull : (fun t : ℝ => (∫ τ : ℝ, h₁ τ * h₂ (t - τ)) * star (ctTone ω t)) =
      fun t => ∫ τ : ℝ, h₁ τ * h₂ (t - τ) * star (ctTone ω t) := by
    ext t
    exact (integral_mul_const _ _).symm
  rw [hpull, integral_integral_swap (f := fun t τ => h₁ τ * h₂ (t - τ) * star (ctTone ω t))
    hprod.swap]
  have hτ_eval : ∀ τ : ℝ,
      (∫ t : ℝ, h₁ τ * h₂ (t - τ) * star (ctTone ω t)) =
        (h₁ τ * star (ctTone ω τ)) * ∫ u : ℝ, h₂ u * star (ctTone ω u) := by
    intro τ
    have hrew : (fun t : ℝ => h₁ τ * h₂ (t - τ) * star (ctTone ω t)) =
        fun t => (h₁ τ * star (ctTone ω τ)) * (h₂ (t - τ) * star (ctTone ω (t - τ))) := by
      ext t
      have hsplit : ctTone ω t = ctTone ω τ * ctTone ω (t - τ) := by
        rw [← ctTone_add]; congr 1; ring
      rw [hsplit, star_mul]
      ring
    rw [hrew, integral_const_mul,
      integral_sub_right_eq_self (fun u => h₂ u * star (ctTone ω u)) τ]
  simp_rw [hτ_eval, integral_mul_const]

/-! ## Eigenfunctions and Filtering of Periodic Signals (Oppenheim §§ 3.2, 3.8) -/

/-- `ctTone ω` is an eigenfunction of any `L¹` continuous-time LTI filter with
eigenvalue `ctFreqResponse h ω`. -/
theorem hasCTConv_ctTone {h : CTSignal ℂ} (hh : Integrable h) (ω : ℝ) :
    HasCTConv (ctTone ω) h (fun t => ctFreqResponse h ω * ctTone ω t) := by
  have hbnd : ∀ t : ℝ, ‖ctTone ω t‖ ≤ 1 := fun t => by rw [ctTone_norm]
  have hconv := (hasCTConv_of_bounded_integrable zero_le_one
    (continuous_ctTone ω).aestronglyMeasurable hbnd hh).1
  intro t
  have hc := (hconv t).comm
  refine ⟨(hconv t).1, ?_⟩
  change ctConv (ctTone ω) h t = ctFreqResponse h ω * ctTone ω t
  rw [← hc.2]
  have hrew : (fun τ : ℝ => h τ * ctTone ω (t - τ)) =
      fun τ => ctTone ω t * (h τ * star (ctTone ω τ)) := by
    ext τ
    have hsplit : ctTone ω (t - τ) = ctTone ω t * star (ctTone ω τ) := by
      rw [sub_eq_add_neg, ctTone_add, ctTone_neg_time]
    rw [hsplit]
    ring
  rw [hrew, integral_const_mul, mul_comm]
  rfl

/-- `dtTone Ω` is an eigenfunction of any `ℓ¹` discrete-time LTI filter with
eigenvalue `dtFreqResponse h Ω`. -/
theorem hasDTConv_dtTone {h : DTSignal ℂ} (hh : Summable (fun k : ℤ => ‖h k‖)) (Ω : ℝ) :
    HasDTConv (dtTone Ω) h (fun n => dtFreqResponse h Ω * dtTone Ω n) := by
  have hsum : Summable (fun k : ℤ => h k * star (dtTone Ω k)) := by
    refine Summable.of_norm_bounded hh fun k => ?_
    rw [norm_mul, norm_star, dtTone_norm, mul_one]
  intro n
  refine HasDTConvAt.comm ?_
  have hs := hsum.hasSum.mul_right (dtTone Ω n)
  refine hs.congr_fun fun k => ?_
  have hsplit : dtTone Ω (n - k) = star (dtTone Ω k) * dtTone Ω n := by
    rw [sub_eq_add_neg, dtTone_add, dtTone_neg_time, mul_comm]
  rw [hsplit]
  ring

/-- Filtering an `N`-periodic discrete-time signal through an `ℓ¹` LTI system
yields an `N`-periodic output whose DTFS coefficients multiply by `H(e^{j k 2π/N})`. -/
theorem hasDTConv_periodic_fourier {N : ℕ} (hN : 0 < N) {x h : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) (hh : Summable (fun k : ℤ => ‖h k‖)) :
    HasDTConv x h
      (dtFourierSynth N
        (fun k => dtFreqResponse h ((k : ℝ) * dtFundamentalFreq N) * dtFourierCoeff N x k)) := by
  intro n
  let a := dtFourierCoeff N x
  let b : ℤ → ℂ := fun k => dtFreqResponse h ((k : ℝ) * dtFundamentalFreq N) * a k
  have hterm : ∀ k ∈ Finset.range N,
      HasDTConvAt (fun m => a (k : ℤ) * dtTone (((k : ℤ) : ℝ) * dtFundamentalFreq N) m) h n
        (b (k : ℤ) * dtTone (((k : ℤ) : ℝ) * dtFundamentalFreq N) n) := by
    intro k _
    have heig := hasDTConv_dtTone hh (((k : ℤ) : ℝ) * dtFundamentalFreq N) n
    have hsc := heig.mul_left (a (k : ℤ))
    simpa only [HasDTConvAt, b, mul_assoc, mul_left_comm] using hsc
  have hsum := hasSum_sum (s := Finset.range N) fun k hk => hterm k hk
  refine hsum.congr_fun fun m => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact (dtFourierSynth_dtFourierCoeff hN hx m).symm

/-- Exact formula for output DTFS coefficients when filtering a periodic input. -/
theorem dtFourierCoeff_dtConv_periodic {N : ℕ} (hN : 0 < N) {x h : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) (hh : Summable (fun k : ℤ => ‖h k‖)) (k : ℤ) :
    dtFourierCoeff N (dtConv x h) k =
      dtFreqResponse h ((k : ℝ) * dtFundamentalFreq N) * dtFourierCoeff N x k := by
  let b : ℤ → ℂ := fun m =>
    dtFreqResponse h ((m : ℝ) * dtFundamentalFreq N) * dtFourierCoeff N x m
  have hb_per : Function.Periodic b (N : ℤ) := by
    intro m
    dsimp only [b]
    have hH : dtFreqResponse h (((m + (N : ℤ) : ℤ) : ℝ) * dtFundamentalFreq N) =
        dtFreqResponse h ((m : ℝ) * dtFundamentalFreq N) := by
      have hω : ((m + (N : ℤ) : ℤ) : ℝ) * dtFundamentalFreq N =
          (m : ℝ) * dtFundamentalFreq N + 2 * Real.pi := by
        simp only [dtFundamentalFreq]
        push_cast
        field_simp [Nat.cast_ne_zero.mpr hN.ne']
      rw [hω]
      exact dtFreqResponse_periodic h _
    rw [hH, (dtFourierCoeff_periodic hN.ne' x) m]
  rw [(hasDTConv_periodic_fourier hN hx hh).eq_dtConv, dtFourierCoeff_dtFourierSynth hN hb_per k]

/-- Output average power of an `N`-periodic signal filtered by an `ℓ¹` LTI system. -/
theorem dtPower_dtConv_periodic {N : ℕ} (hN : 0 < N) {x h : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) (hh : Summable (fun k : ℤ => ‖h k‖)) :
    HasDTPower (dtConv x h)
      (∑ k ∈ Finset.range N,
        ‖dtFreqResponse h ((k : ℝ) * dtFundamentalFreq N)‖ ^ 2 *
          ‖dtFourierCoeff N x k‖ ^ 2) := by
  have hy_per : Function.Periodic (dtConv x h) (N : ℤ) := by
    rw [(hasDTConv_periodic_fourier hN hx hh).eq_dtConv]
    exact dtFourierSynth_periodic hN.ne' _
  have hpow := dtPower_of_dtFourierCoeff hN hy_per
  have hsum_eq :
      (∑ k ∈ Finset.range N, ‖dtFourierCoeff N (dtConv x h) k‖ ^ 2) =
        ∑ k ∈ Finset.range N,
          ‖dtFreqResponse h ((k : ℝ) * dtFundamentalFreq N)‖ ^ 2 *
            ‖dtFourierCoeff N x k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dtFourierCoeff_dtConv_periodic hN hx hh (k : ℤ), norm_mul, mul_pow]
    simp only [Int.cast_natCast]
  rwa [hsum_eq] at hpow

/-- Filtering a `T`-periodic continuous-time signal with absolutely summable
Fourier series through an `L¹` LTI system multiplies each Fourier coefficient by
`H(j k ω₀)`. -/
theorem hasCTConv_periodic_fourier {T : ℝ} (hT : 0 < T) {x h : CTSignal ℂ} {a : ℤ → ℂ}
    (hh : Integrable h) (ha : Summable (fun k : ℤ => ‖a k‖))
    (hx : HasCTFourierSeries T x a) :
    let b : ℤ → ℂ := fun k => ctFreqResponse h ((k : ℝ) * ctFundamentalFreq T) * a k
    let y : CTSignal ℂ := fun t => ∑' k : ℤ, b k * ctTone ((k : ℝ) * ctFundamentalFreq T) t
    HasCTFourierSeries T y b ∧ HasCTConv x h y ∧ (∀ k : ℤ, ctFourierCoeff T y k = b k) := by
  intro b y
  have hH_le : ∀ k : ℤ, ‖ctFreqResponse h ((k : ℝ) * ctFundamentalFreq T)‖ ≤ ∫ τ : ℝ, ‖h τ‖ :=
    fun k => ctFreqResponse_norm_le hh _
  have hb_sum : Summable (fun k : ℤ => ‖b k‖) := by
    refine Summable.of_norm_bounded (ha.mul_left (∫ τ : ℝ, ‖h τ‖)) fun k => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
    exact mul_le_mul_of_nonneg_right (hH_le k) (norm_nonneg _)
  have hy_fs : HasCTFourierSeries T y b := by
    intro t
    have hts : Summable (fun k : ℤ => b k * ctTone ((k : ℝ) * ctFundamentalFreq T) t) := by
      refine Summable.of_norm_bounded hb_sum fun k => ?_
      rw [norm_mul, ctTone_norm, mul_one]
    exact hts.hasSum
  have hy_coeff : ∀ k : ℤ, ctFourierCoeff T y k = b k :=
    ctFourierCoeff_of_summable hT hb_sum hy_fs
  have hconv : HasCTConv x h y := by
    intro t
    have hbnd_x : ∀ τ : ℝ, ‖x τ‖ ≤ ∑' k : ℤ, ‖a k‖ := by
      intro τ
      refine le_of_tendsto (hx τ).norm ?_
      filter_upwards with s
      refine (norm_sum_le s _).trans ?_
      refine (Finset.sum_le_sum fun k _ => ?_).trans
        (ha.sum_le_tsum s fun _ _ => norm_nonneg _)
      rw [norm_mul, ctTone_norm, mul_one]
    have hx_cont : Continuous x := continuous_of_hasCTFourierSeries ha hx
    have hconv_ex := (hasCTConv_of_bounded_integrable
      (tsum_nonneg fun _ => norm_nonneg _) hx_cont.aestronglyMeasurable hbnd_x hh).1 t
    refine ⟨hconv_ex.1, ?_⟩
    have hcomm := hconv_ex.comm
    let F : ℤ → ℝ → ℂ := fun k u =>
      a k * ctTone ((k : ℝ) * ctFundamentalFreq T) (t - u) * h u
    have hF_meas : ∀ k : ℤ, AEStronglyMeasurable (F k) volume := fun k =>
      (((continuous_ctTone _).comp (continuous_const.sub continuous_id)).const_mul
        (a k)).aestronglyMeasurable.mul hh.aestronglyMeasurable
    have hF_bound : ∀ k : ℤ, ∀ᵐ u ∂volume, ‖F k u‖ ≤ ‖a k‖ * ‖h u‖ := by
      intro k
      filter_upwards with u
      rw [norm_mul, norm_mul, ctTone_norm, mul_one]
    have hF_sum_bound : ∀ᵐ u ∂volume, Summable (fun k : ℤ => ‖a k‖ * ‖h u‖) :=
      Filter.Eventually.of_forall fun u => ha.mul_right ‖h u‖
    have hF_int_bound : Integrable (fun u : ℝ => ∑' k : ℤ, ‖a k‖ * ‖h u‖) volume := by
      have heq : (fun u : ℝ => ∑' k : ℤ, ‖a k‖ * ‖h u‖) =
          fun u => (∑' k : ℤ, ‖a k‖) * ‖h u‖ := funext fun u => ha.tsum_mul_right _
      rw [heq]
      exact hh.norm.const_mul _
    have hF_lim : ∀ᵐ u ∂volume, HasSum (fun k : ℤ => F k u) (x (t - u) * h u) := by
      filter_upwards with u
      exact (hx (t - u)).mul_right (h u)
    have hsum_int := hasSum_integral_of_dominated_convergence
      (fun k u => ‖a k‖ * ‖h u‖) hF_meas hF_bound hF_sum_bound hF_int_bound hF_lim
    have hterm_int : ∀ k : ℤ,
        ∫ u : ℝ, F k u = b k * ctTone ((k : ℝ) * ctFundamentalFreq T) t := by
      intro k
      have heq : (fun u : ℝ => F k u) =
          fun u => (a k * ctTone ((k : ℝ) * ctFundamentalFreq T) t) *
            (h u * star (ctTone ((k : ℝ) * ctFundamentalFreq T) u)) := by
        ext u
        have hsplit : ctTone ((k : ℝ) * ctFundamentalFreq T) (t - u) =
            ctTone ((k : ℝ) * ctFundamentalFreq T) t *
              star (ctTone ((k : ℝ) * ctFundamentalFreq T) u) := by
          rw [sub_eq_add_neg, ctTone_add, ctTone_neg_time]
        dsimp only [F]
        rw [hsplit]
        ring
      rw [heq, integral_const_mul]
      change (a k * ctTone ((k : ℝ) * ctFundamentalFreq T) t) *
          ctFreqResponse h ((k : ℝ) * ctFundamentalFreq T) =
        b k * ctTone ((k : ℝ) * ctFundamentalFreq T) t
      dsimp only [b]
      ring
    have hsum_eq :
        HasSum (fun k : ℤ => b k * ctTone ((k : ℝ) * ctFundamentalFreq T) t)
          (∫ u : ℝ, h u * x (t - u)) := by
      have hint_comm : (∫ u : ℝ, x (t - u) * h u) = ∫ u : ℝ, h u * x (t - u) :=
        integral_congr_ae (Filter.Eventually.of_forall fun u : ℝ => mul_comm (x (t - u)) (h u))
      rw [← hint_comm]
      exact hsum_int.congr_fun fun k => (hterm_int k).symm
    change ctConv x h t = ∑' k : ℤ, b k * ctTone ((k : ℝ) * ctFundamentalFreq T) t
    rw [← hcomm.2, hsum_eq.tsum_eq]
  exact ⟨hy_fs, hconv, hy_coeff⟩

/-! ## Concrete Filter Frequency Responses (Oppenheim §§ 3.9–3.10) -/

/-- Causal first-order RC / exponential lowpass filter `h(t) = a e^{-at} u(t)`
(`a > 0`) has frequency response `H(jω) = a / (a + jω)`. -/
theorem ctFreqResponse_rcLowpass {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ctFreqResponse (fun t => ((a * rightExponential a t : ℝ) : ℂ)) ω =
      (a : ℂ) / ((a : ℂ) + (ω : ℂ) * Complex.I) := by
  set z : ℂ := -((a : ℂ) + (ω : ℂ) * Complex.I)
  have hz_re : z.re < 0 := by
    dsimp only [z]
    simp [ha]
  have hz_ne : z ≠ 0 := by
    intro h0
    have : z.re = 0 := by simp [h0]
    linarith
  have heq :
      (fun τ : ℝ => ((a * rightExponential a τ : ℝ) : ℂ) * star (ctTone ω τ)) =
        (Set.Ici (0 : ℝ)).indicator (fun τ => (a : ℂ) * Complex.exp (z * (τ : ℂ))) := by
    ext τ
    by_cases hτ : 0 ≤ τ
    · rw [Set.indicator_of_mem hτ]
      simp only [rightExponential, hτ, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_exp]
      rw [conj_ctTone]
      simp only [ctTone, z, mul_assoc]
      congr 1
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp [rightExponential, Set.indicator, hτ]
  unfold ctFreqResponse
  rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_complex_Ioi hz_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, z]
  field_simp [hz_ne]

/-- Causal first-order discrete-time recursive filter `h[n] = r^n u[n]`
(`|r| < 1`) has frequency response `H(e^{jΩ}) = 1 / (1 - r e^{-jΩ})`. -/
theorem dtFreqResponse_firstOrder {r : ℝ} (hr : |r| < 1) (Ω : ℝ) :
    dtFreqResponse (fun n => (rightGeometric r n : ℂ)) Ω =
      1 / (1 - (r : ℂ) * dtTone (-Ω) 1) := by
  set z : ℂ := (r : ℂ) * dtTone (-Ω) 1
  have hz_norm : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, dtTone_norm, mul_one]
    exact hr
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := fun _ _ h => Int.ofNat.inj h
  have hsum : HasSum (fun k : ℤ => (rightGeometric r k : ℂ) * star (dtTone Ω k)) (1 - z)⁻¹ := by
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro k hk
      have hneg : ¬ 0 ≤ k := fun hk' => hk ⟨k.toNat, Int.toNat_of_nonneg hk'⟩
      simp [rightGeometric, hneg]
    · have heq : (fun n : ℕ => (rightGeometric r (n : ℤ) : ℂ) * star (dtTone Ω (n : ℤ))) =
          fun n => z ^ n := by
        ext n
        simp only [rightGeometric, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
        rw [conj_dtTone]
        simp only [Complex.ofReal_pow, z, mul_pow, dtTone, ctTone, ← Complex.exp_natCast_mul]
        congr 1
        · congr 1
          push_cast
          ring
      change HasSum (fun n : ℕ => (rightGeometric r (n : ℤ) : ℂ) * star (dtTone Ω (n : ℤ)))
        (1 - z)⁻¹
      rw [heq]
      exact hasSum_geometric_of_norm_lt_one hz_norm
  unfold dtFreqResponse
  rw [hsum.tsum_eq, one_div]

/-- Causal `M`-point moving-average FIR filter (`h[n] = 1/M` on `0 ≤ n < M`). -/
noncomputable def dtMovingAvgImpulse (M : ℕ) : DTSignal ℂ :=
  fun n => if 0 ≤ n ∧ n < (M : ℤ) then ((1 / (M : ℝ) : ℝ) : ℂ) else 0

/-- Frequency response of the causal `M`-point moving-average filter (`M > 0`). -/
theorem dtFreqResponse_movingAvg {M : ℕ} (_hM : 0 < M) (Ω : ℝ) :
    dtFreqResponse (dtMovingAvgImpulse M) Ω =
      ((1 / (M : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.range M, dtTone (-Ω) (n : ℤ) := by
  unfold dtFreqResponse dtMovingAvgImpulse
  let s : Finset ℤ := (Finset.range M).map ⟨Int.ofNat, Int.ofNat_injective⟩
  have hfin : ∀ k : ℤ,
      (if 0 ≤ k ∧ k < (M : ℤ) then ((1 / (M : ℝ) : ℝ) : ℂ) else 0) * star (dtTone Ω k) =
        if k ∈ s then ((1 / (M : ℝ) : ℝ) : ℂ) * dtTone (-Ω) k else 0 := by
    intro k
    by_cases hk : 0 ≤ k ∧ k < (M : ℤ)
    · have hmem : k ∈ s := Finset.mem_map.mpr
        ⟨k.toNat, Finset.mem_range.mpr (by omega), by simp [Int.toNat_of_nonneg hk.1]⟩
      simp [hk, hmem, conj_dtTone]
    · have hmem : k ∉ s := by
        intro hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hm
        rw [Finset.mem_range] at hn
        exact hk ⟨Int.natCast_nonneg n, Int.ofNat_lt.mpr hn⟩
      simp [hk, hmem]
  simp_rw [hfin]
  rw [tsum_eq_sum (s := s) (fun k hk => by simp [hk])]
  have hs_sum :
      (∑ k ∈ s, if k ∈ s then ((1 / (M : ℝ) : ℝ) : ℂ) * dtTone (-Ω) k else 0) =
        ∑ k ∈ s, ((1 / (M : ℝ) : ℝ) : ℂ) * dtTone (-Ω) k :=
    Finset.sum_congr rfl fun k hk => by simp [hk]
  rw [hs_sum, Finset.sum_map, ← Finset.mul_sum]
  rfl

/-- First-difference discrete-time highpass filter `δ[n] - δ[n - 1]`. -/
def dtFirstDiffImpulse : DTSignal ℂ :=
  fun n => (dtImpulse n : ℂ) - (dtImpulse (n - 1) : ℂ)

/-- Frequency response of the first-difference highpass filter:
`H(e^{jΩ}) = 1 - e^{-jΩ}`. -/
theorem dtFreqResponse_firstDiff (Ω : ℝ) :
    dtFreqResponse dtFirstDiffImpulse Ω = 1 - dtTone (-Ω) 1 := by
  unfold dtFreqResponse dtFirstDiffImpulse
  have heq : ∀ k : ℤ,
      ((dtImpulse k : ℂ) - (dtImpulse (k - 1) : ℂ)) * star (dtTone Ω k) =
        (if k = 0 then (1 : ℂ) else 0) + (if k = 1 then -dtTone (-Ω) 1 else 0) := by
    intro k
    by_cases h0 : k = 0
    · subst h0; simp [dtImpulse, dtTone, ctTone]
    · by_cases h1 : k = 1
      · subst h1; simp [dtImpulse, conj_dtTone]
      · have hsub : k - 1 ≠ 0 := sub_ne_zero.mpr h1
        simp [dtImpulse, h0, hsub, h1]
  simp_rw [heq]
  have hhas0 : HasSum (fun k : ℤ => if k = (0 : ℤ) then (1 : ℂ) else 0) 1 :=
    hasSum_ite_eq 0 1
  have hhas1 : HasSum (fun k : ℤ => if k = (1 : ℤ) then -dtTone (-Ω) 1 else 0)
      (-dtTone (-Ω) 1) :=
    hasSum_ite_eq 1 (-dtTone (-Ω) 1)
  have hsum := hhas0.add hhas1
  simpa [sub_eq_add_neg] using hsum.tsum_eq

end SignalProcessingLib
