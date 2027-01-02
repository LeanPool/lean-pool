/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.CTFourierSeries
public import LeanPool.SignalProcessingLib.Signals.OneSided
public import LeanPool.SignalProcessingLib.Systems.FrequencyResponse
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Continuous-Time Fourier Transform (Oppenheim §§ 4.1–4.2, 4.3.6–4.3.7)

This module defines the angular-frequency continuous-time Fourier transform
(`ctFourierTransform`) and inverse transform (`ctFourierInv`), bridges them to
Mathlib's cyclic-frequency Fourier operators `𝓕` and `𝓕⁻`, and establishes
continuity, the Riemann–Lebesgue lemma, Fourier inversion, duality, Parseval's
energy theorem, and standard Table 4.2 transform pairs (one-sided and symmetric
exponentials, rectangular pulse, Gaussian, and ideal lowpass sinc kernel).
-/

@[expose] public section

open MeasureTheory Filter Topology Real
open scoped FourierTransform InnerProductSpace

namespace SignalProcessingLib

/-! ## Definitions and Mathlib Fourier Bridge -/

/-- Continuous-time Fourier transform analysis integral (Oppenheim eq. 4.9):
`X(jω) = ∫_{-∞}^{∞} x(t) e^{-jωt} dt`. -/
noncomputable def ctFourierTransform (x : CTSignal ℂ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, x t * star (ctTone ω t)

/-- Inverse continuous-time Fourier transform synthesis integral (Oppenheim eq. 4.8):
`x(t) = (1 / 2π) ∫_{-∞}^{∞} X(jω) e^{jωt} dω`. -/
noncomputable def ctFourierInv (X : CTSignal ℂ) (t : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ω : ℝ, X ω * ctTone ω t

/-- Two-sided symmetric decaying exponential `e^{-a|t|}`. -/
noncomputable def ctSymmetricExp (a : ℝ) : CTSignal ℂ :=
  fun t => ((Real.exp (-a * |t|) : ℝ) : ℂ)

/-- Rectangular pulse supported on `(-T₁, T₁)`. -/
noncomputable def ctRectPulse (T₁ : ℝ) : CTSignal ℂ :=
  fun t => if |t| < T₁ then 1 else 0

/-- Complex Gaussian waveform `e^{-a t²}`. -/
noncomputable def ctGaussian (a : ℝ) : CTSignal ℂ :=
  fun t => Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)

/-- Bandlimited ideal lowpass sinc kernel `(sin(W t)) / (π t)` extended to
`W / π` at `t = 0`. -/
noncomputable def ctSinc (W : ℝ) : CTSignal ℂ :=
  fun t =>
    if t = 0 then ((W / Real.pi : ℝ) : ℂ)
    else Complex.sin ((W * t : ℝ)) / ((Real.pi * t : ℝ) : ℂ)

@[simp]
theorem ctFourierTransform_eq_ctFreqResponse : ctFourierTransform = ctFreqResponse :=
  rfl

/-- Bridge from angular-frequency `ctFourierTransform` to Mathlib's `𝓕` at
cyclic frequency `ω / (2π)`. -/
theorem ctFourierTransform_eq_fourier (x : CTSignal ℂ) (ω : ℝ) :
    ctFourierTransform x ω = 𝓕 x (ω / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold ctFourierTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [conj_ctTone, ctTone, smul_eq_mul, mul_comm (x t)]
  congr 2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Bridge from `ctFourierInv` to Mathlib's `𝓕⁻`. -/
theorem ctFourierInv_eq_fourierInv (X : CTSignal ℂ) (t : ℝ) :
    ctFourierInv X t = 𝓕⁻ (fun ξ : ℝ => X (2 * Real.pi * ξ)) t := by
  rw [Real.fourierInv_eq']
  simp only [RCLike.inner_apply, conj_trivial]
  unfold ctFourierInv
  have hsub := Measure.integral_comp_mul_left (fun ω : ℝ => X ω * ctTone ω t) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr (mul_pos two_pos Real.pi_pos))] at hsub
  have hrew : (fun ξ : ℝ => X (2 * Real.pi * ξ) * ctTone (2 * Real.pi * ξ) t) =
      fun ξ => Complex.exp (↑(2 * Real.pi * (t * ξ)) * Complex.I) • X (2 * Real.pi * ξ) := by
    ext ξ
    rw [smul_eq_mul, mul_comm (X (2 * Real.pi * ξ))]
    simp only [ctTone]
    refine congrArg (· * X (2 * Real.pi * ξ)) (congrArg Complex.exp ?_)
    push_cast
    ring
  rw [← hrew]
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ω : ℝ, X ω * ctTone ω t =
    ∫ ξ : ℝ, (fun ω : ℝ => X ω * ctTone ω t) (2 * Real.pi * ξ)
  rw [hsub, Complex.real_smul, one_div]

lemma integrable_fourier_iff_ctFourierTransform (x : CTSignal ℂ) :
    Integrable (𝓕 x) ↔ Integrable (ctFourierTransform x) := by
  have heq : (fun ω : ℝ => ctFourierTransform x ω) = fun ω => 𝓕 x ((2 * Real.pi)⁻¹ * ω) := by
    ext ω
    rw [ctFourierTransform_eq_fourier, div_eq_inv_mul]
  change Integrable (𝓕 x) ↔ Integrable (fun ω : ℝ => ctFourierTransform x ω)
  rw [heq]
  exact (integrable_comp_mul_left_iff (g := 𝓕 x)
    (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))).symm

/-! ## Regularity, Decay, Inversion, Duality, and Parseval (§§ 4.1, 4.3.6–4.3.7) -/

/-- Norm bound `‖X(jω)‖ ≤ ∫ |x(t)| dt`. -/
theorem ctFourierTransform_norm_le {x : CTSignal ℂ} (hx : Integrable x) (ω : ℝ) :
    ‖ctFourierTransform x ω‖ ≤ ∫ t : ℝ, ‖x t‖ :=
  ctFreqResponse_norm_le hx ω

/-- Continuity of the Fourier transform of any `L¹` waveform. -/
theorem ctFourierTransform_continuous {x : CTSignal ℂ} (hx : Integrable x) :
    Continuous (ctFourierTransform x) := by
  have hf_cont : Continuous (𝓕 x) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hx
  have heq : ctFourierTransform x = fun ω => 𝓕 x (ω / (2 * Real.pi)) :=
    funext fun ω => ctFourierTransform_eq_fourier x ω
  rw [heq]
  exact hf_cont.comp (continuous_id.div_const _)

/-- Riemann–Lebesgue lemma: the Fourier transform vanishes at `±∞`. -/
theorem ctFourierTransform_tendsto_zero (x : CTSignal ℂ) :
    Tendsto (ctFourierTransform x) (cocompact ℝ) (𝓝 0) := by
  have heq : ctFourierTransform x = fun ω => 𝓕 x ((2 * Real.pi)⁻¹ * ω) := by
    ext ω
    rw [ctFourierTransform_eq_fourier, div_eq_inv_mul]
  rw [heq]
  have hc : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hmul : Tendsto (fun ω : ℝ => (2 * Real.pi)⁻¹ * ω) (cocompact ℝ) (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact ((tendsto_id.const_mul_atBot hc).mono_right le_sup_left).sup
      ((tendsto_id.const_mul_atTop hc).mono_right le_sup_right)
  exact (Real.zero_at_infty_fourier x).comp hmul

/-- Pointwise Fourier inversion at every point of continuity when both `x`
and `ctFourierTransform x` are integrable. -/
theorem ctFourierInv_ctFourierTransform_at {x : CTSignal ℂ}
    (hx : Integrable x) (hX : Integrable (ctFourierTransform x)) {t : ℝ}
    (ht : ContinuousAt x t) :
    ctFourierInv (ctFourierTransform x) t = x t := by
  have hX' : Integrable (𝓕 x) := (integrable_fourier_iff_ctFourierTransform x).mpr hX
  have heq : (fun ξ : ℝ => ctFourierTransform x (2 * Real.pi * ξ)) = 𝓕 x := by
    ext ξ
    rw [ctFourierTransform_eq_fourier]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [ctFourierInv_eq_fourierInv, heq]
  exact hx.fourierInv_fourier_eq hX' ht

/-- Global Fourier inversion for continuous `L¹` waveforms whose transform
is also `L¹`. -/
theorem ctFourierInv_ctFourierTransform {x : CTSignal ℂ}
    (hc : Continuous x) (hx : Integrable x) (hX : Integrable (ctFourierTransform x)) :
    ctFourierInv (ctFourierTransform x) = x :=
  funext fun _ => ctFourierInv_ctFourierTransform_at hx hX hc.continuousAt

/-- Duality of the continuous-time Fourier transform (Oppenheim § 4.3.6):
`𝓕(ctFourierTransform x)(t) = 2π x(-t)` at points of continuity of `x`. -/
theorem ctFourierTransform_duality {x : CTSignal ℂ}
    (hx : Integrable x) (hX : Integrable (ctFourierTransform x)) {t : ℝ}
    (ht : ContinuousAt x (-t)) :
    ctFourierTransform (ctFourierTransform x) t = ((2 * Real.pi : ℝ) : ℂ) * x (-t) := by
  have hinv := ctFourierInv_ctFourierTransform_at hx hX ht
  have heq : ctFourierTransform (ctFourierTransform x) t =
      ((2 * Real.pi : ℝ) : ℂ) * ctFourierInv (ctFourierTransform x) (-t) := by
    unfold ctFourierTransform ctFourierInv
    have hrew : (fun ω : ℝ =>
        (∫ t_1 : ℝ, x t_1 * star (ctTone ω t_1)) * star (ctTone t ω)) =
        fun ω => (∫ t_1 : ℝ, x t_1 * star (ctTone ω t_1)) * ctTone ω (-t) := by
      ext ω
      rw [conj_ctTone]
      simp only [ctTone]
      congr 2
      push_cast
      ring
    rw [hrew]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    push_cast
    field_simp [hpi]
  rw [heq, hinv]

/-- Generalized Parseval (Plancherel inner-product) relation for `L¹` signals
with `y` continuous and `ctFourierTransform y` integrable. -/
theorem ctFourierTransform_parseval_inner {x y : CTSignal ℂ}
    (hx : Integrable x) (hy : Integrable y) (hY : Integrable (ctFourierTransform y))
    (hyc : Continuous y) :
    (∫ t : ℝ, x t * star (y t)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ω : ℝ, ctFourierTransform x ω * star (ctFourierTransform y ω) := by
  have hy_inv : ∀ t : ℝ, star (y t) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ω : ℝ, star (ctFourierTransform y ω) * star (ctTone ω t) := by
    intro t
    have hinv := congrArg star (congrFun (ctFourierInv_ctFourierTransform hyc hy hY) t)
    rw [← hinv]
    unfold ctFourierInv
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, ← integral_conj]
  have hrew : (fun t : ℝ => x t * star (y t)) =
      fun t => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ω : ℝ, x t * (star (ctFourierTransform y ω) * star (ctTone ω t)) := by
    ext t
    calc x t * star (y t)
        = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (x t * ∫ ω : ℝ, star (ctFourierTransform y ω) * star (ctTone ω t)) := by
            rw [hy_inv t]; ring
      _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ ω : ℝ, x t * (star (ctFourierTransform y ω) * star (ctTone ω t)) := by
            rw [← integral_const_mul]
  have hY_star : Integrable (fun ω => star (ctFourierTransform y ω)) := by
    refine hY.norm.mono' (continuous_star.comp_aestronglyMeasurable hY.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [norm_star]
  have hprod : Integrable
      (fun z : ℝ × ℝ => x z.1 * (star (ctFourierTransform y z.2) * star (ctTone z.2 z.1)))
      (volume.prod volume) := by
    have hc_tone : Continuous (fun z : ℝ × ℝ => star (ctTone z.2 z.1)) := by
      unfold ctTone
      fun_prop
    rw [integrable_prod_iff]
    · refine ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
      · have hc_ω : Continuous (fun ω : ℝ => star (ctTone ω t)) := by
          unfold ctTone; fun_prop
        refine (hY.norm.const_mul ‖x t‖).mono'
          ((hY_star.aestronglyMeasurable.mul hc_ω.aestronglyMeasurable).const_mul (x t)) ?_
        filter_upwards with ω
        rw [norm_mul, norm_mul, norm_star, norm_star, ctTone_norm, mul_one]
      · have heq :
            (fun t : ℝ => ∫ ω : ℝ, ‖x t * (star (ctFourierTransform y ω) * star (ctTone ω t))‖) =
              fun t => ‖x t‖ * ∫ ω : ℝ, ‖ctFourierTransform y ω‖ := by
          ext t
          have hpt :
              (fun ω : ℝ => ‖x t * (star (ctFourierTransform y ω) * star (ctTone ω t))‖) =
                fun ω => ‖x t‖ * ‖ctFourierTransform y ω‖ := by
            ext ω
            rw [norm_mul, norm_mul, norm_star, norm_star, ctTone_norm, mul_one]
          rw [hpt, integral_const_mul]
        rw [heq]
        exact hx.norm.mul_const _
    · exact (hx.aestronglyMeasurable.comp_fst).mul
        ((hY_star.aestronglyMeasurable.comp_snd).mul hc_tone.aestronglyMeasurable)
  rw [hrew, integral_const_mul, integral_integral_swap
    (f := fun t ω => x t * (star (ctFourierTransform y ω) * star (ctTone ω t))) hprod]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  have heq : (fun t : ℝ => x t * (star (ctFourierTransform y ω) * star (ctTone ω t))) =
      fun t => star (ctFourierTransform y ω) * (x t * star (ctTone ω t)) := by
    ext t; ring
  rw [heq, integral_const_mul]
  unfold ctFourierTransform
  ring

/-- Parseval's energy theorem for continuous-time Fourier transforms
(Oppenheim eq. 4.44): `∫ |x(t)|² dt = (1/2π) ∫ |X(jω)|² dω`. -/
theorem ctFourierTransform_parseval {x : CTSignal ℂ}
    (hc : Continuous x) (hx : Integrable x) (hX : Integrable (ctFourierTransform x)) :
    (∫ t : ℝ, ‖x t‖ ^ 2) = (1 / (2 * Real.pi)) * ∫ ω : ℝ, ‖ctFourierTransform x ω‖ ^ 2 := by
  have hinner := ctFourierTransform_parseval_inner hx hx hX hc
  have hlhs : (fun t : ℝ => x t * star (x t)) = fun t => (↑(‖x t‖ ^ 2) : ℂ) := by
    ext t
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm,
      ← Complex.star_def]
  have hrhs :
      (fun ω : ℝ => ctFourierTransform x ω * star (ctFourierTransform x ω)) =
        fun ω => (↑(‖ctFourierTransform x ω‖ ^ 2) : ℂ) := by
    ext ω
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm,
      ← Complex.star_def]
  rw [hlhs, hrhs] at hinner
  change (∫ t : ℝ, ((‖x t‖ ^ 2 : ℝ) : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ω : ℝ, ((‖ctFourierTransform x ω‖ ^ 2 : ℝ) : ℂ) at hinner
  rw [integral_complex_ofReal (f := fun t => ‖x t‖ ^ 2),
    integral_complex_ofReal (f := fun ω => ‖ctFourierTransform x ω‖ ^ 2)] at hinner
  have hre := congrArg Complex.re hinner
  simpa [Complex.re_ofReal_mul] using hre

/-- Total energy of a continuous `L¹` waveform with `L¹` Fourier transform
expressed via Parseval's spectral energy integral. -/
theorem ctEnergy_of_ctFourierTransform {x : CTSignal ℂ}
    (hc : Continuous x) (hx : Integrable x) (hX : Integrable (ctFourierTransform x)) :
    HasCTEnergy x ((1 / (2 * Real.pi)) * ∫ ω : ℝ, ‖ctFourierTransform x ω‖ ^ 2) := by
  have hinv := ctFourierInv_ctFourierTransform hc hx hX
  have hbound : ∀ t : ℝ, ‖x t‖ ≤ (1 / (2 * Real.pi)) * ∫ ω : ℝ, ‖ctFourierTransform x ω‖ := by
    intro t
    conv_lhs => rw [← hinv]
    unfold ctFourierInv
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1
    ext ω
    rw [norm_mul, ctTone_norm, mul_one]
  have hx2 : Integrable (fun t : ℝ => ‖x t‖ ^ 2) := by
    refine Integrable.mono'
      (hx.norm.const_mul ((1 / (2 * Real.pi)) * ∫ ω : ℝ, ‖ctFourierTransform x ω‖))
      (hc.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm (‖x t‖)]
    exact mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg _)
  exact ⟨hx2, ctFourierTransform_parseval hc hx hX⟩

/-! ## Worked Transform Pairs (Oppenheim Examples 4.1–4.5, Table 4.2) -/

/-- Causal decaying exponential transform pair (`a > 0`):
`e^{-a t} u(t) ↔ 1 / (a + jω)`. -/
theorem ctFourierTransform_rightExponential {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ctFourierTransform (fun t => (rightExponential a t : ℂ)) ω =
      1 / ((a : ℂ) + (ω : ℂ) * Complex.I) := by
  have hrc := ctFreqResponse_rcLowpass ha ω
  have hrew : (fun τ : ℝ => ((a * rightExponential a τ : ℝ) : ℂ) * star (ctTone ω τ)) =
      fun τ => (a : ℂ) * ((rightExponential a τ : ℂ) * star (ctTone ω τ)) := by
    ext τ
    push_cast
    ring
  change ctFreqResponse (fun t => (rightExponential a t : ℂ)) ω = _
  unfold ctFreqResponse at hrc ⊢
  rw [hrew, integral_const_mul] at hrc
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  exact mul_left_cancel₀ haC (by rw [hrc]; field_simp [haC])

/-- Two-sided decaying exponential transform pair (`a > 0`):
`e^{-a |t|} ↔ 2a / (a² + ω²)`. -/
theorem ctFourierTransform_symmetricExp {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ctFourierTransform (ctSymmetricExp a) ω =
      (2 * (a : ℂ)) / ((a : ℂ) ^ 2 + (ω : ℂ) ^ 2) := by
  have hint_pos : Integrable (fun t : ℝ => (rightExponential a t : ℂ)) :=
    ((integrable_rightExponential_iff a).mpr ha).ofReal
  have hint_neg : Integrable (fun t : ℝ => (rightExponential a (-t) : ℂ)) := hint_pos.comp_neg
  have hsplit : (fun t : ℝ => ctSymmetricExp a t * star (ctTone ω t)) =ᵐ[volume]
      fun t => (rightExponential a t : ℂ) * star (ctTone ω t) +
        (rightExponential a (-t) : ℂ) * star (ctTone ω t) := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht0
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · have hneg : ¬ 0 ≤ t := not_le.mpr hlt
      have hpos : 0 ≤ -t := by linarith
      simp [ctSymmetricExp, rightExponential, hneg, hpos, abs_of_neg hlt]
    · have hpos : 0 ≤ t := hgt.le
      have hneg : ¬ 0 ≤ -t := by linarith
      simp [ctSymmetricExp, rightExponential, hpos, hneg, abs_of_pos hgt]
  have hi1 : Integrable (fun t : ℝ => (rightExponential a t : ℂ) * star (ctTone ω t)) := by
    refine Integrable.mono' hint_pos.norm
      (hint_pos.aestronglyMeasurable.mul (continuous_star_ctTone ω).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul, norm_star, ctTone_norm, mul_one]
  have hi2 : Integrable (fun t : ℝ => (rightExponential a (-t) : ℂ) * star (ctTone ω t)) := by
    refine Integrable.mono' hint_neg.norm
      (hint_neg.aestronglyMeasurable.mul (continuous_star_ctTone ω).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul, norm_star, ctTone_norm, mul_one]
  unfold ctFourierTransform
  rw [integral_congr_ae hsplit, integral_add hi1 hi2]
  have h1 : (∫ t : ℝ, (rightExponential a t : ℂ) * star (ctTone ω t)) =
      1 / ((a : ℂ) + (ω : ℂ) * Complex.I) :=
    ctFourierTransform_rightExponential ha ω
  have h2 : (∫ t : ℝ, (rightExponential a (-t) : ℂ) * star (ctTone ω t)) =
      1 / ((a : ℂ) - (ω : ℂ) * Complex.I) := by
    have hneg_tone : (fun t : ℝ => (rightExponential a (-t) : ℂ) * star (ctTone ω t)) =
        fun t => (fun u : ℝ => (rightExponential a u : ℂ) * star (ctTone (-ω) u)) (-t) := by
      ext t
      congr 1
      rw [conj_ctTone, conj_ctTone]
      simp only [ctTone]
      congr 1
      push_cast
      ring
    rw [hneg_tone, integral_neg_eq_self
      (fun u : ℝ => (rightExponential a u : ℂ) * star (ctTone (-ω) u))]
    have hexp := ctFourierTransform_rightExponential ha (-ω)
    unfold ctFourierTransform at hexp
    simpa [Complex.ofReal_neg, sub_eq_add_neg] using hexp
  rw [h1, h2]
  have hz1 : (a : ℂ) + (ω : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hz2 : (a : ℂ) - (ω : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hsum_ne : (a : ℂ) ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := by
    have hfac : (a : ℂ) ^ 2 + (ω : ℂ) ^ 2 =
        ((a : ℂ) + (ω : ℂ) * Complex.I) * ((a : ℂ) - (ω : ℂ) * Complex.I) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hfac]
    exact mul_ne_zero hz1 hz2
  field_simp [hz1, hz2, hsum_ne]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Rectangular pulse transform pair (`T₁ > 0`):
`1_{|t| < T₁} ↔ 2 sin(ω T₁) / ω` (and `2 T₁` at `ω = 0`). -/
theorem ctFourierTransform_rectPulse {T₁ : ℝ} (hT₁ : 0 < T₁) (ω : ℝ) :
    ctFourierTransform (ctRectPulse T₁) ω =
      if ω = 0 then ((2 * T₁ : ℝ) : ℂ)
      else (2 : ℂ) * Complex.sin ((ω * T₁ : ℝ)) / (ω : ℂ) := by
  have hind : (fun t : ℝ => ctRectPulse T₁ t * star (ctTone ω t)) =ᵐ[volume]
      (Set.Ioc (-T₁) T₁).indicator (fun t => star (ctTone ω t)) := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ -T₁ ∧ t ≠ T₁ := by
      refine Filter.Eventually.and (ae_iff.mpr (by simp)) (ae_iff.mpr (by simp))
    filter_upwards [hne] with t ⟨_, ht2⟩
    by_cases hIoc : t ∈ Set.Ioc (-T₁) T₁
    · have habs : |t| < T₁ := abs_lt.mpr ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ht2⟩
      simp [ctRectPulse, Set.indicator, hIoc, habs]
    · have hnot : ¬ |t| < T₁ := by
        intro habs
        exact hIoc ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
      simp [ctRectPulse, Set.indicator, hIoc, hnot]
  unfold ctFourierTransform
  rw [integral_congr_ae hind, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  by_cases hω : ω = 0
  · subst hω
    simp [ctTone, Complex.real_smul]
    ring
  · rw [ite_eq_right_iff.mpr fun h => absurd h hω]
    set c : ℂ := -((ω : ℂ) * Complex.I)
    have hc : c ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero)
    have heq : (fun t : ℝ => star (ctTone ω t)) = fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
      ext t
      rw [conj_ctTone]
      simp only [ctTone, c]
      congr 1
      push_cast
      ring
    rw [heq, integral_exp_mul_complex hc, Complex.sin]
    have h1 : c * (T₁ : ℂ) = -(((ω * T₁ : ℝ) : ℂ) * Complex.I) := by
      simp only [c]; push_cast; ring
    have h2 : c * ((-T₁ : ℝ) : ℂ) = ((ω * T₁ : ℝ) : ℂ) * Complex.I := by
      simp only [c, Complex.ofReal_neg]; push_cast; ring
    rw [h1, h2]
    simp only [c]
    have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hωC, hI]
    rw [Complex.I_sq]
    ring

/-- Gaussian transform pair (`a > 0`):
`e^{-a t²} ↔ √(π / a) e^{-ω² / (4a)}`. -/
theorem ctFourierTransform_gaussian {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ctFourierTransform (ctGaussian a) ω =
      ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(ω : ℂ) ^ 2 / (4 * (a : ℂ))) := by
  rw [ctFourierTransform_eq_fourier]
  have hre : 0 < (a : ℂ).re := by simpa using ha
  have hg := fourier_gaussian_innerProductSpace (V := ℝ) hre (ω / (2 * Real.pi))
  have heq : (fun v : ℝ => Complex.exp (-(a : ℂ) * ‖v‖ ^ 2)) = ctGaussian a := by
    ext v
    rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
    simp [ctGaussian]
  rw [heq] at hg
  rw [hg]
  simp only [Module.finrank_self, Nat.cast_one]
  congr 2
  simp only [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, div_pow]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

/-- Ideal lowpass filter impulse response (`W > 0`): inverse Fourier transform of
`ctRectPulse W` is `ctSinc W`. -/
theorem ctFourierInv_rectPulse {W : ℝ} (hW : 0 < W) (t : ℝ) :
    ctFourierInv (ctRectPulse W) t = ctSinc W t := by
  have hind : (fun ω : ℝ => ctRectPulse W ω * ctTone ω t) =ᵐ[volume]
      (Set.Ioc (-W) W).indicator (fun ω => ctTone ω t) := by
    have hne : ∀ᵐ ω : ℝ ∂volume, ω ≠ -W ∧ ω ≠ W := by
      refine Filter.Eventually.and (ae_iff.mpr (by simp)) (ae_iff.mpr (by simp))
    filter_upwards [hne] with ω ⟨_, h2⟩
    by_cases hIoc : ω ∈ Set.Ioc (-W) W
    · have habs : |ω| < W := abs_lt.mpr ⟨hIoc.1, lt_of_le_of_ne hIoc.2 h2⟩
      simp [ctRectPulse, Set.indicator, hIoc, habs]
    · have hnot : ¬ |ω| < W := by
        intro habs
        exact hIoc ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
      simp [ctRectPulse, Set.indicator, hIoc, hnot]
  unfold ctFourierInv
  rw [integral_congr_ae hind, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  by_cases ht : t = 0
  · subst ht
    simp [ctSinc, ctTone, Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring
  · simp only [ctSinc, ht, ↓reduceIte]
    set c : ℂ := (t : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
    have heq : (fun ω : ℝ => ctTone ω t) = fun ω : ℝ => Complex.exp (c * (ω : ℂ)) := by
      ext ω
      simp only [ctTone, c]
      congr 1
      push_cast
      ring
    rw [heq, integral_exp_mul_complex hc, Complex.sin]
    have h1 : c * (W : ℂ) = ((W * t : ℝ) : ℂ) * Complex.I := by
      simp only [c]; push_cast; ring
    have h2 : c * ((-W : ℝ) : ℂ) = -(((W * t : ℝ) : ℂ) * Complex.I) := by
      simp only [c, Complex.ofReal_neg]; push_cast; ring
    rw [h1, h2]
    simp only [c]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp [htC, hpi, hI]
    rw [Complex.I_sq]
    ring

end SignalProcessingLib
