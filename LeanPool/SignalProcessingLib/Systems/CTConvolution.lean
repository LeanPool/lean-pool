/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Correlation
public import LeanPool.SignalProcessingLib.Signals.OneSided
public import LeanPool.SignalProcessingLib.Signals.Pulses
public import LeanPool.SignalProcessingLib.Systems.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuous-time convolution

Convolution is specified as a predicate `HasCTConvAt` combining Bochner
integrability with the integral value, so non-integrable waveforms do not
collapse to zero. Existence is proved for `L¹ × L∞` pairs, finite-energy
measurable pairs (via correlation–convolution duality), and causal signals on
compact intervals `[0, t]`.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory

noncomputable section

section TranslationHelpers

private theorem integrable_add_right_iff' {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (t : ℝ) :
    Integrable (fun u => f (u + t)) ↔ Integrable f :=
  ⟨fun h => by simpa using h.comp_add_right (-t), fun h => h.comp_add_right t⟩

private theorem integrable_sub_right_iff' {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (t : ℝ) :
    Integrable (fun u => f (u - t)) ↔ Integrable f := by
  simpa only [sub_eq_add_neg] using integrable_add_right_iff' f (-t)

private theorem integrable_sub_left_iff {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (t : ℝ) :
    Integrable (fun τ => f (t - τ)) ↔ Integrable f := by
  have he : (fun τ : ℝ => f (t - τ)) = fun τ => (fun u => f (u + t)) ((-1 : ℝ) * τ) := by
    funext τ
    congr 1
    ring
  rw [he, integrable_comp_mul_left_iff (fun u => f (u + t)) (by norm_num : (-1 : ℝ) ≠ 0),
    integrable_add_right_iff']

private theorem integral_sub_left_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (t : ℝ) :
    (∫ τ : ℝ, f (t - τ)) = ∫ u : ℝ, f u := by
  have he : (fun τ : ℝ => f (t - τ)) = fun τ => (fun u => f (u + t)) ((-1 : ℝ) * τ) := by
    funext τ
    congr 1
    ring
  rw [he, Measure.integral_comp_mul_left (fun u => f (u + t)) (-1),
    integral_add_right_eq_self f t]
  simp

end TranslationHelpers

section Definitions

variable {K : Type*} [NormedCommRing K] [NormedSpace ℝ K]

/-- Existence and value of the continuous-time convolution `(x * h)(t)`. -/
def HasCTConvAt (x h : CTSignal K) (t : ℝ) (v : K) : Prop :=
  Integrable (fun τ => x τ * h (t - τ)) ∧ (∫ τ, x τ * h (t - τ)) = v

/-- Pointwise existence of the continuous-time convolution at every time `t`. -/
def HasCTConv (x h y : CTSignal K) : Prop :=
  ∀ t, HasCTConvAt x h t (y t)

/-- Totalized continuous-time convolution, meaningful when `HasCTConv` holds. -/
def ctConv (x h : CTSignal K) : CTSignal K :=
  fun t => ∫ τ, x τ * h (t - τ)

/-- The convolution operator associated with a fixed impulse response. -/
def ctConvSystem (h : CTSignal K) : System ℝ K :=
  fun x => ctConv x h

variable {x h y z : CTSignal K} {t : ℝ} {v w : K}

theorem HasCTConvAt.unique (ha : HasCTConvAt x h t v) (hb : HasCTConvAt x h t w) :
    v = w :=
  ha.2.symm.trans hb.2

theorem HasCTConv.unique (ha : HasCTConv x h y) (hb : HasCTConv x h z) : y = z :=
  funext fun t => (ha t).unique (hb t)

theorem HasCTConv.eq_ctConv (ha : HasCTConv x h y) : ctConv x h = y :=
  funext fun t => (ha t).2

theorem HasCTConvAt.comm (ha : HasCTConvAt x h t v) : HasCTConvAt h x t v := by
  have he : (fun τ => h τ * x (t - τ)) = fun τ => (fun u => x u * h (t - u)) (t - τ) := by
    funext τ
    simp only [sub_sub_cancel, mul_comm]
  rw [HasCTConvAt, he, integrable_sub_left_iff (fun u => x u * h (t - u)) t,
    integral_sub_left_eq (fun u => x u * h (t - u)) t]
  exact ha

theorem HasCTConv.comm (ha : HasCTConv x h y) : HasCTConv h x y :=
  fun t => (ha t).comm

theorem ctConv_comm (x h : CTSignal K) : ctConv x h = ctConv h x := by
  funext t
  have he : (fun τ => h τ * x (t - τ)) = fun τ => (fun u => x u * h (t - u)) (t - τ) := by
    funext τ
    simp only [sub_sub_cancel, mul_comm]
  change (∫ τ, x τ * h (t - τ)) = ∫ τ, h τ * x (t - τ)
  rw [he, integral_sub_left_eq (fun u => x u * h (t - u)) t]

theorem HasCTConv.shift_left (ha : HasCTConv x h y) (d : ℝ) :
    HasCTConv (shift d x) h (shift d y) := by
  intro t
  have he : (fun τ => shift d x τ * h (t - τ)) =
      fun τ => (fun u => x u * h (t - d - u)) (τ - d) := by
    funext τ
    simp only [shift, sub_sub_sub_cancel_right]
  rw [HasCTConvAt, he, integrable_sub_right_iff' (fun u => x u * h (t - d - u)) d,
    integral_sub_right_eq_self (fun u => x u * h (t - d - u)) d]
  exact ha (t - d)

theorem HasCTConv.shift_right (ha : HasCTConv x h y) (d : ℝ) :
    HasCTConv x (shift d h) (shift d y) := by
  intro t
  simpa only [HasCTConvAt, shift, sub_right_comm t _ d] using ha (t - d)

theorem hasCTConv_zero_left (h : CTSignal K) : HasCTConv 0 h 0 := by
  intro t
  simp [HasCTConvAt]

theorem hasCTConv_zero_right (x : CTSignal K) : HasCTConv x 0 0 := by
  intro t
  simp [HasCTConvAt]

theorem HasCTConv.add_left {z w : CTSignal K}
    (hx : HasCTConv x h y) (hz : HasCTConv z h w) :
    HasCTConv (x + z) h (y + w) := by
  intro t
  simp only [HasCTConvAt, Pi.add_apply, add_mul]
  exact ⟨(hx t).1.add (hz t).1, by rw [integral_add (hx t).1 (hz t).1, (hx t).2, (hz t).2]⟩

theorem HasCTConv.add_right {g w : CTSignal K}
    (hh : HasCTConv x h y) (hg : HasCTConv x g w) :
    HasCTConv x (h + g) (y + w) := by
  intro t
  simp only [HasCTConvAt, Pi.add_apply, mul_add]
  exact ⟨(hh t).1.add (hg t).1, by rw [integral_add (hh t).1 (hg t).1, (hh t).2, (hg t).2]⟩

theorem HasCTConv.smul_left {K : Type*} [RCLike K]
    {x h y : CTSignal K} (hx : HasCTConv x h y) (a : K) :
    HasCTConv (a • x) h (a • y) := by
  intro t
  simp only [HasCTConvAt, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact ⟨(hx t).1.const_mul a, by rw [integral_const_mul, (hx t).2]⟩

theorem HasCTConv.smul_right {K : Type*} [RCLike K]
    {x h y : CTSignal K} (hx : HasCTConv x h y) (a : K) :
    HasCTConv x (a • h) (a • y) :=
  ((hx.comm).smul_left a).comm

end Definitions

section DualityAndExistence

/-- Cross-correlation is convolution with the time-reversed second signal. -/
theorem hasCorrelation_iff_hasCTConvAt (x y : CTSignal ℝ) (τ r : ℝ) :
    HasCorrelation x y τ r ↔ HasCTConvAt x (reflect y) τ r := by
  have he : (fun u => x u * reflect y (τ - u)) =
      fun u => (fun w => x (w + τ) * y w) (u - τ) := by
    funext u
    simp [reflect, sub_add_cancel]
  rw [HasCTConvAt, HasCorrelation, he,
    integrable_sub_right_iff' (fun w => x (w + τ) * y w) τ,
    integral_sub_right_eq_self (fun w => x (w + τ) * y w) τ]

/-- Convolution of a bounded measurable waveform with an `L¹` impulse response. -/
theorem hasCTConv_of_bounded_integrable {K : Type*} [NormedCommRing K] [NormedAlgebra ℝ K]
    {x h : CTSignal K} {B : ℝ} (_hB : 0 ≤ B)
    (mx : AEStronglyMeasurable x volume) (hx : ∀ t, ‖x t‖ ≤ B) (hh : Integrable h) :
    HasCTConv x h (ctConv x h) ∧ ∀ t, ‖ctConv x h t‖ ≤ B * ∫ τ, ‖h τ‖ := by
  have hi (t : ℝ) : Integrable (fun τ => x τ * h (t - τ)) := by
    have hht : Integrable (fun τ => h (t - τ)) := (integrable_sub_left_iff h t).mpr hh
    refine (hht.norm.const_mul B).mono' ?_ ?_
    · have hm : AEStronglyMeasurable (fun τ => h (t - τ)) volume := hht.aestronglyMeasurable
      exact mx.mul hm
    · filter_upwards with τ
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hx τ) (norm_nonneg _))
  refine ⟨fun t => ⟨hi t, rfl⟩, fun t => ?_⟩
  have hht : Integrable (fun τ => h (t - τ)) := (integrable_sub_left_iff h t).mpr hh
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : (∫ τ, ‖x τ * h (t - τ)‖) ≤ ∫ τ, B * ‖h (t - τ)‖ := by
    refine integral_mono (hi t).norm (hht.norm.const_mul B) fun τ => ?_
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hx τ) (norm_nonneg _))
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_sub_left_eq (fun u => ‖h u‖) t]

/-- Finite-energy measurable real waveforms have a pointwise well-defined convolution
bounded in magnitude by the geometric mean of their energies. -/
theorem hasCTConv_of_finiteEnergy {x h : CTSignal ℝ} {E F : ℝ}
    (hx : HasCTEnergy x E) (hy : HasCTEnergy h F)
    (mx : Measurable x) (mh : Measurable h) (t : ℝ) :
    ∃ v, HasCTConvAt x h t v ∧ v ^ 2 ≤ E * F := by
  have hry : HasCTEnergy (reflect h) F := hy.reflected
  have mry : Measurable (reflect h) := mh.comp measurable_neg
  obtain ⟨r, hr⟩ := correlation_exists hx hry mx mry t
  refine ⟨r, ?_, hr.sq_le hx hry⟩
  simpa only [reflect_reflect] using (hasCorrelation_iff_hasCTConvAt x (reflect h) t r).mp hr

/-- Causal waveforms vanish in convolution for `t < 0` and reduce to `[0, t]` otherwise. -/
theorem hasCTConvAt_of_causal {K : Type*} [NormedCommRing K] [NormedSpace ℝ K]
    {x h : CTSignal K} (hx : ∀ τ < 0, x τ = 0) (hh : ∀ τ < 0, h τ = 0) (t : ℝ) :
    (t < 0 → HasCTConvAt x h t 0) ∧
      (0 ≤ t → (IntegrableOn (fun τ => x τ * h (t - τ)) (Set.Icc 0 t) ↔
        Integrable (fun τ => x τ * h (t - τ))) ∧
        (∫ τ, x τ * h (t - τ)) = ∫ τ in Set.Icc 0 t, x τ * h (t - τ)) := by
  constructor
  · intro ht
    have hz : (fun τ => x τ * h (t - τ)) = 0 := by
      funext τ
      by_cases hτ : τ < 0
      · simp [hx τ hτ]
      · have hsub : t - τ < 0 := by linarith
        simp [hh (t - τ) hsub]
    rw [HasCTConvAt, hz]
    simp
  · intro ht
    have hind : (fun τ => x τ * h (t - τ)) =
        (Set.Icc 0 t).indicator (fun τ => x τ * h (t - τ)) := by
      funext τ
      by_cases h0 : 0 ≤ τ <;> by_cases h1 : τ ≤ t
      · simp [Set.indicator, h0, h1]
      · have hsub : t - τ < 0 := by linarith
        simp [Set.indicator, h0, h1, hh (t - τ) hsub]
      · have hlt : τ < 0 := lt_of_not_ge h0
        simp [Set.indicator, h0, hx τ hlt]
      · have hlt : τ < 0 := lt_of_not_ge h0
        simp [Set.indicator, h0, hx τ hlt]
    constructor
    · conv_rhs => rw [hind]
      exact (integrable_indicator_iff measurableSet_Icc).symm
    · conv_lhs => rw [hind]
      exact integral_indicator measurableSet_Icc

end DualityAndExistence

section Examples

open Real

/-- Oppenheim Example 2.6: convolving a causal exponential with a unit step. -/
theorem hasCTConv_rightExponential_ctStep {a : ℝ} (ha : a ≠ 0) :
    HasCTConv (rightExponential a) ctStep
      (fun t => if 0 ≤ t then (1 - exp (-a * t)) / a else 0) := by
  intro t
  have hcas := hasCTConvAt_of_causal
    (x := rightExponential a) (h := ctStep)
    (fun τ hτ => by simp [rightExponential, not_le.mpr hτ])
    (fun τ hτ => by simp [ctStep, not_le.mpr hτ]) t
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    have hval : ∀ τ ∈ Set.Icc 0 t,
        rightExponential a τ * ctStep (t - τ) = exp (-a * τ) := by
      intro τ hτ
      simp only [Set.mem_Icc] at hτ
      simp [rightExponential, ctStep, hτ.1, sub_nonneg.mpr hτ.2]
    have hi_on : IntegrableOn (fun τ => rightExponential a τ * ctStep (t - τ))
        (Set.Icc 0 t) := by
      refine (ContinuousOn.integrableOn_Icc (Continuous.continuousOn ?_)).congr_fun
        (fun τ hτ => (hval τ hτ).symm) measurableSet_Icc
      fun_prop
    have hi := (hcas.2 ht).1.mp hi_on
    refine ⟨hi, ?_⟩
    rw [(hcas.2 ht).2, setIntegral_congr_fun measurableSet_Icc hval,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    have hd : ∀ τ ∈ Set.uIcc 0 t,
        HasDerivAt (fun s => -exp (-a * s) / a) (exp (-a * τ)) τ := by
      intro τ _
      have h1 := (((hasDerivAt_id' τ).const_mul (-a)).exp.neg).div_const a
      convert h1 using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun τ => exp (-a * τ)).intervalIntegrable _ _)]
    simp only [mul_zero, exp_zero]
    field_simp
    ring
  · have hlt : t < 0 := lt_of_not_ge ht
    simp only [ht, ↓reduceIte]
    exact hcas.1 hlt

/-- Continuous-time symmetric triangular pulse supported on `[0, 2w]`. -/
def ctTriangle (w : ℝ) : CTSignal ℝ :=
  fun t => if 0 ≤ t ∧ t < w then t else if w ≤ t ∧ t < 2 * w then 2 * w - t else 0

/-- Oppenheim Example 2.7: self-convolution of a pulse of width `w > 0` is a triangle. -/
theorem hasCTConv_ctPulse_self {w : ℝ} (hw : 0 < w) :
    HasCTConv (ctPulse w) (ctPulse w) (ctTriangle w) := by
  intro t
  let g : ℝ → ℝ := (Set.Ioc (max 0 (t - w)) (min w t)).indicator (fun _ => 1)
  have hae : (fun τ => ctPulse w τ * ctPulse w (t - τ)) =ᵐ[volume] g := by
    have hzero : volume ({0, w} : Set ℝ) = 0 :=
      (Set.toFinite ({0, w} : Set ℝ)).countable.measure_zero volume
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun τ hτ => ?_) hzero
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    apply hτ
    have hmem : ctPulse w τ * ctPulse w (t - τ) =
        if 0 ≤ τ ∧ τ < w ∧ t - w < τ ∧ τ ≤ t then 1 else 0 := by
      simp only [ctPulse, Set.indicator, Set.mem_Ico]
      by_cases h1 : 0 ≤ τ ∧ τ < w
      · by_cases h2 : 0 ≤ t - τ ∧ t - τ < w
        · simp [h1, h2, show t - w < τ by linarith, show τ ≤ t by linarith]
        · have h2' : ¬ (τ ≤ t ∧ t - τ < w) := fun h => h2 ⟨sub_nonneg.mpr h.1, h.2⟩
          have h3' : ¬ (t - w < τ ∧ τ ≤ t) := fun h => h2 ⟨sub_nonneg.mpr h.2, by linarith⟩
          simp [h1, h2', h3']
      · have hnot' : ¬ (0 ≤ τ ∧ τ < w ∧ t - w < τ ∧ τ ≤ t) := fun h => h1 ⟨h.1, h.2.1⟩
        simp [h1, hnot']
    rw [hmem]
    simp only [g, Set.indicator, Set.mem_Ioc, max_lt_iff, le_min_iff]
    by_cases h1 : 0 < τ ∧ τ ≤ w ∧ t - w < τ ∧ τ ≤ t
    · have h0 : 0 ≤ τ := h1.1.le
      have hw' : τ < w := lt_of_le_of_ne h1.2.1 hnot.2
      simp [h0, hw', h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
    · have hn : ¬ (0 ≤ τ ∧ τ < w ∧ t - w < τ ∧ τ ≤ t) := by
        intro h2
        exact h1 ⟨lt_of_le_of_ne h2.1 (Ne.symm hnot.1), h2.2.1.le, h2.2.2.1, h2.2.2.2⟩
      have hn' : ¬ ((0 < τ ∧ t - w < τ) ∧ τ ≤ w ∧ τ ≤ t) := by
        intro h2
        exact h1 ⟨h2.1.1, h2.2.1, h2.1.2, h2.2.2⟩
      simp [hn, hn']
  have hg_int : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)
  refine ⟨hg_int.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  have hint : (∫ τ, g τ) =
      if max 0 (t - w) ≤ min w t then min w t - max 0 (t - w) else 0 := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
    split_ifs with hle
    · rw [Real.volume_real_Ioc_of_le hle]
    · rw [Set.Ioc_eq_empty_of_le (not_le.mp hle).le, measureReal_empty]
  rw [hint]
  unfold ctTriangle
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hnot : ¬ max 0 (t - w) ≤ min w t := by
      have h1 : min w t ≤ t := min_le_right w t
      have h2 : 0 ≤ max 0 (t - w) := le_max_left 0 (t - w)
      linarith
    simp [hnot, not_le.mpr ht0, show ¬ w ≤ t by linarith]
  · rcases lt_or_ge t w with htw | htw
    · have hle : max 0 (t - w) ≤ min w t := by
        rw [max_eq_left (by linarith), min_eq_right htw.le]
        exact ht0
      simp only [hle, ht0, htw, and_self, ↓reduceIte]
      rw [max_eq_left (by linarith), min_eq_right htw.le, sub_zero]
    · rcases lt_or_ge t (2 * w) with ht2w | ht2w
      · have hle : max 0 (t - w) ≤ min w t := by
          rw [max_eq_right (by linarith), min_eq_left htw]
          linarith
        have hnot1 : ¬ (0 ≤ t ∧ t < w) := fun h => h.2.not_ge htw
        simp only [hle, hnot1, htw, ht2w, and_self, ↓reduceIte]
        rw [max_eq_right (by linarith), min_eq_left htw]
        ring
      · have hif : (if max 0 (t - w) ≤ min w t then min w t - max 0 (t - w) else 0) = 0 := by
          split_ifs with hle
          · rw [max_eq_right (by linarith), min_eq_left htw] at hle ⊢
            linarith
          · rfl
        have hnot1 : ¬ (0 ≤ t ∧ t < w) := fun h => h.2.not_ge htw
        have hnot2 : ¬ (w ≤ t ∧ t < 2 * w) := fun h => h.2.not_ge ht2w
        simp only [hif, hnot1, hnot2, ↓reduceIte]

/-- Oppenheim Example 2.8 (distinct rates): convolution of two causal exponentials. -/
theorem hasCTConv_rightExponential_distinct {a b : ℝ} (hab : a ≠ b) :
    HasCTConv (rightExponential a) (rightExponential b)
      (fun t => if 0 ≤ t then (exp (-b * t) - exp (-a * t)) / (a - b) else 0) := by
  intro t
  have hcas := hasCTConvAt_of_causal
    (x := rightExponential a) (h := rightExponential b)
    (fun τ hτ => by simp [rightExponential, not_le.mpr hτ])
    (fun τ hτ => by simp [rightExponential, not_le.mpr hτ]) t
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    have hval : ∀ τ ∈ Set.Icc 0 t,
        rightExponential a τ * rightExponential b (t - τ) =
          exp (-b * t) * exp ((b - a) * τ) := by
      intro τ hτ
      simp only [Set.mem_Icc] at hτ
      simp only [rightExponential, hτ.1, sub_nonneg.mpr hτ.2, ↓reduceIte, ← exp_add]
      congr 1
      ring
    have hi_on : IntegrableOn
        (fun τ => rightExponential a τ * rightExponential b (t - τ)) (Set.Icc 0 t) := by
      refine (ContinuousOn.integrableOn_Icc (Continuous.continuousOn ?_)).congr_fun
        (fun τ hτ => (hval τ hτ).symm) measurableSet_Icc
      fun_prop
    refine ⟨(hcas.2 ht).1.mp hi_on, ?_⟩
    rw [(hcas.2 ht).2, setIntegral_congr_fun measurableSet_Icc hval,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    have hd : ∀ τ ∈ Set.uIcc 0 t,
        HasDerivAt (fun s => exp (-b * t) * exp ((b - a) * s) / (b - a))
          (exp (-b * t) * exp ((b - a) * τ)) τ := by
      intro τ _
      have h1 := (((hasDerivAt_id' τ).const_mul (b - a)).exp.const_mul (exp (-b * t))).div_const
        (b - a)
      convert h1 using 1
      field_simp [sub_ne_zero.mpr hab.symm]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun τ => exp (-b * t) * exp ((b - a) * τ)).intervalIntegrable
        _ _)]
    simp only [mul_zero, exp_zero, mul_one]
    have hexp : exp (-b * t) * exp ((b - a) * t) = exp (-a * t) := by
      rw [← exp_add]
      congr 1
      ring
    rw [hexp]
    field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hab.symm]
    ring
  · have hlt : t < 0 := lt_of_not_ge ht
    simp only [ht, ↓reduceIte]
    exact hcas.1 hlt

/-- Oppenheim Example 2.8 (equal rates): self-convolution of a causal exponential. -/
theorem hasCTConv_rightExponential_self (a : ℝ) :
    HasCTConv (rightExponential a) (rightExponential a)
      (fun t => if 0 ≤ t then t * exp (-a * t) else 0) := by
  intro t
  have hcas := hasCTConvAt_of_causal
    (x := rightExponential a) (h := rightExponential a)
    (fun τ hτ => by simp [rightExponential, not_le.mpr hτ])
    (fun τ hτ => by simp [rightExponential, not_le.mpr hτ]) t
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    have hval : ∀ τ ∈ Set.Icc 0 t,
        rightExponential a τ * rightExponential a (t - τ) = exp (-a * t) := by
      intro τ hτ
      simp only [Set.mem_Icc] at hτ
      simp only [rightExponential, hτ.1, sub_nonneg.mpr hτ.2, ↓reduceIte, ← exp_add]
      congr 1
      ring
    have hi_on : IntegrableOn
        (fun τ => rightExponential a τ * rightExponential a (t - τ)) (Set.Icc 0 t) := by
      refine (ContinuousOn.integrableOn_Icc (Continuous.continuousOn ?_)).congr_fun
        (fun τ hτ => (hval τ hτ).symm) measurableSet_Icc
      fun_prop
    refine ⟨(hcas.2 ht).1.mp hi_on, ?_⟩
    rw [(hcas.2 ht).2, setIntegral_congr_fun measurableSet_Icc hval,
      setIntegral_const, Real.volume_real_Icc_of_le ht, sub_zero, smul_eq_mul]
  · have hlt : t < 0 := lt_of_not_ge ht
    simp only [ht, ↓reduceIte]
    exact hcas.1 hlt

end Examples

end

end SignalProcessingLib
