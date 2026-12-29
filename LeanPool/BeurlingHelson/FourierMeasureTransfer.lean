/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.WeakMeasureCore
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Characters, pushforwards and masked Fourier transforms -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierMeasureTransfer
open MeasureTheory Complex
open scoped BigOperators
variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- The character `exp (i t x)` of the real line. -/
def χ (t x : ℝ) : ℂ := Complex.exp ((t*x:ℝ)*Complex.I)

theorem χ_norm (t x : ℝ) : ‖χ t x‖ = 1 := by
  unfold χ
  rw [Complex.norm_exp]
  simp

theorem χ_measurable (t : ℝ) : Measurable (χ t) := by
  unfold χ
  fun_prop

theorem χ_conj (t x : ℝ) : (starRingEnd ℂ) (χ (-t) x) = χ t x := by
  unfold χ
  rw [← Complex.exp_conj]
  simp

private theorem boundedInt (f : X → ℂ) (C : ℝ) (hm : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- The pushforward along `d` of the measure `μ` weighted by the density `r`. -/
def posPush (d r : X → ℝ) : Measure ℝ :=
  Measure.map d (μ.withDensity (fun x => ENNReal.ofReal (r x)))

theorem posPush_finite (d r : X → ℝ) (C : ℝ) (hrm : Measurable r)
    (hr : ∀ x, |r x| ≤ C) : IsFiniteMeasure (posPush μ d r) := by
  have hI : Integrable r μ :=
    (integrable_const C).mono' hrm.aestronglyMeasurable (Filter.Eventually.of_forall
      (fun x => by simpa [Real.norm_eq_abs] using hr x))
  let : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (r x))) :=
    isFiniteMeasure_withDensity_ofReal hI.2
  unfold posPush
  infer_instance

omit [IsFiniteMeasure μ] in
theorem posPush_integral (d r : X → ℝ) (F : ℝ → ℂ)
    (hdm : Measurable d) (hrm : Measurable r) (hFm : Measurable F) :
    (∫ y, F y ∂posPush μ d r) = ∫ x, ((max (r x) 0 : ℝ):ℂ)*F (d x) ∂μ := by
  unfold posPush
  rw [integral_map hdm.aemeasurable hFm.aestronglyMeasurable]
  change (∫ x, F (d x) ∂μ.withDensity (ENNReal.ofReal ∘ r)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hrm)
      (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change (ENNReal.ofReal (r x)).toReal • F (d x) = _
    rw [ENNReal.toReal_ofReal']
    simp [Complex.real_smul])

theorem signedPush_integral (d r : X → ℝ) (F : ℝ → ℂ) (C D : ℝ)
    (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hdm : Measurable d) (hrm : Measurable r) (hFm : Measurable F)
    (hr : ∀ x, |r x| ≤ C) (hF : ∀ y, ‖F y‖ ≤ D) :
    (∫ x, (r x:ℂ)*F (d x) ∂μ) =
      (∫ y, F y ∂posPush μ d r) - (∫ y, F y ∂posPush μ d (fun x => -r x)) := by
  rw [posPush_integral μ d r F hdm hrm hFm,
      posPush_integral μ d (fun x => -r x) F hdm hrm.neg hFm]
  have hI (s : X → ℝ) (hsm : Measurable s) (hs : ∀ x, |s x| ≤ C) :
      Integrable (fun x => ((max (s x) 0 : ℝ):ℂ)*F (d x)) μ := by
    apply boundedInt μ _ (C*D)
        ((Complex.measurable_ofReal.comp (hsm.max measurable_const)).mul (hFm.comp hdm))
    intro x
    change ‖((max (s x) 0:ℝ):ℂ)*F (d x)‖ ≤ C*D
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le (le_trans (le_abs_self _) (hs x)) hC)
      (hF (d x)) (norm_nonneg _) hC
  rw [← integral_sub (hI r hrm hr) (hI (fun x => -r x) hrm.neg (fun x => by simpa using hr x))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change (r x:ℂ)*F (d x) = ((max (r x) 0:ℝ):ℂ)*F (d x)-((max (-r x) 0:ℝ):ℂ)*F (d x)
    by_cases hx : 0 ≤ r x
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      push_cast
      ring
    · rw [max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx))]
      push_cast
      ring)

theorem realWeighted_char (d r : X → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hdm : Measurable d) (hrm : Measurable r) (hr : ∀ x, |r x| ≤ C) (t : ℝ) :
    (∫ x, (r x:ℂ)*χ t (d x) ∂μ) =
      charFun (posPush μ d r) t - charFun (posPush μ d (fun x => -r x)) t := by
  rw [signedPush_integral μ d r (χ t) C 1 hC (by norm_num) hdm hrm (χ_measurable t) hr
    (fun y => (χ_norm t y).le)]
  simp only [charFun_apply_real, χ]
  norm_cast

omit [IsFiniteMeasure μ] in
theorem realWeighted_conj (d r : X → ℝ) (t : ℝ) :
    (starRingEnd ℂ) (∫ x, (r x:ℂ)*χ (-t) (d x) ∂μ) =
      ∫ x, (r x:ℂ)*χ t (d x) ∂μ := by
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change (starRingEnd ℂ) ((r x:ℂ)*χ (-t) (d x)) = _
    rw [map_mul, Complex.conj_ofReal, χ_conj])

theorem realWeighted_unique (d r : X → ℝ) (b : Bool) (C : ℝ) (hC : 0 ≤ C)
    (hdm : Measurable d) (hrm : Measurable r) (hr : ∀ x, |r x| ≤ C)
    (hc : ∀ t : ℝ, (∫ x, (r x:ℂ)*χ t (d x) ∂μ) = if b then 1 else 0)
    (F : ℝ → ℂ) (D : ℝ) (hD : 0 ≤ D) (hFm : Measurable F)
    (hF : ∀ y, ‖F y‖ ≤ D) :
    (∫ x, (r x:ℂ)*F (d x) ∂μ) = if b then F 0 else 0 := by
  let P := posPush μ d r
  let N := posPush μ d (fun x => -r x)
  let Q : Measure ℝ := if b then Measure.dirac 0 else 0
  let : IsFiniteMeasure P := posPush_finite μ d r C hrm hr
  let : IsFiniteMeasure N :=
    posPush_finite μ d (fun x => -r x) C hrm.neg (fun x => by simpa using hr x)
  let : IsFiniteMeasure Q := by dsimp only [Q]; split <;> infer_instance
  have hqchar (t : ℝ) : charFun Q t = if b then 1 else 0 := by
    cases b <;> simp [Q]
  have hPN : P = N + Q := by
    apply Measure.ext_of_charFun
    funext t
    have he := realWeighted_char μ d r C hC hdm hrm hr t
    rw [hc t] at he
    change (if b then 1 else 0) = charFun P t - charFun N t at he
    have hInt (V : Measure ℝ) [IsFiniteMeasure V] : Integrable (χ t) V :=
      (integrable_const (1:ℝ)).mono' (χ_measurable t).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun x => (χ_norm t x).le))
    have hsum : charFun (N+Q) t = charFun N t + charFun Q t := by
      change (∫ x, χ t x ∂(N+Q)) = (∫ x, χ t x ∂N) + ∫ x, χ t x ∂Q
      exact integral_add_measure (hInt N) (hInt Q)
    rw [hsum, hqchar]
    exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)
  have hFQ : (∫ y, F y ∂Q) = if b then F 0 else 0 := by
    cases b <;> simp [Q, integral_dirac]
  rw [signedPush_integral μ d r F C D hC hD hdm hrm hFm hr hF]
  change (∫ y, F y ∂P) - (∫ y, F y ∂N) = _
  rw [hPN, integral_add_measure, hFQ]
  · ring
  all_goals
    apply (integrable_const D).mono' hFm.aestronglyMeasurable
    exact Filter.Eventually.of_forall hF

theorem complexWeighted_split (d : X → ℝ) (ρ : X → ℂ) (F : ℝ → ℂ)
    (C D : ℝ) (hC : 0 ≤ C) (hdm : Measurable d) (hρm : Measurable ρ)
    (hFm : Measurable F) (hρ : ∀ x, ‖ρ x‖ ≤ C) (hF : ∀ y, ‖F y‖ ≤ D) :
    (∫ x, ρ x*F (d x) ∂μ) =
      (∫ x, ((ρ x).re:ℂ)*F (d x) ∂μ) +
        I*(∫ x, ((ρ x).im:ℂ)*F (d x) ∂μ) := by
  have hI (r : X → ℝ) (hrm : Measurable r) (hr : ∀ x, |r x| ≤ C) :
      Integrable (fun x => (r x:ℂ)*F (d x)) μ := by
    apply boundedInt μ _ (C*D) ((Complex.measurable_ofReal.comp hrm).mul (hFm.comp hdm))
    intro x
    change ‖(r x:ℂ)*F (d x)‖ ≤ C*D
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hr x) (hF (d x)) (norm_nonneg _) hC
  have hre := hI (fun x => (ρ x).re) (Complex.continuous_re.measurable.comp hρm)
    (fun x => (Complex.abs_re_le_norm _).trans (hρ x))
  have him := hI (fun x => (ρ x).im) (Complex.continuous_im.measurable.comp hρm)
    (fun x => (Complex.abs_im_le_norm _).trans (hρ x))
  rw [← integral_const_mul, ← integral_add hre (him.const_mul I)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change ρ x * F (d x) = ((ρ x).re:ℂ)*F (d x) + I*(((ρ x).im:ℂ)*F (d x))
    calc
      _ = (((ρ x).re:ℂ)+((ρ x).im:ℂ)*I)*F (d x) := by rw [Complex.re_add_im]
      _ = _ := by ring)

theorem complexWeighted_unique (d : X → ℝ) (ρ : X → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hdm : Measurable d) (hρm : Measurable ρ) (hρ : ∀ x, ‖ρ x‖ ≤ C)
    (hc : ∀ t : ℝ, (∫ x, ρ x*χ t (d x) ∂μ)=1)
    (F : ℝ → ℂ) (D : ℝ) (hD : 0 ≤ D) (hFm : Measurable F)
    (hF : ∀ y, ‖F y‖ ≤ D) :
    (∫ x, ρ x*F (d x) ∂μ) = F 0 := by
  let A (t : ℝ) := ∫ x, ((ρ x).re:ℂ)*χ t (d x) ∂μ
  let B (t : ℝ) := ∫ x, ((ρ x).im:ℂ)*χ t (d x) ∂μ
  have hplus (t : ℝ) : A t + I*B t = 1 := by
    have h := complexWeighted_split μ d ρ (χ t) C 1 hC hdm hρm
      (χ_measurable t) hρ (fun x => (χ_norm t x).le)
    rw [hc t] at h
    exact h.symm
  have hminus (t : ℝ) : A t - I*B t = 1 := by
    have h := congrArg (starRingEnd ℂ) (hplus (-t))
    simp only [map_add, map_mul, Complex.conj_I, map_one] at h
    have hA : (starRingEnd ℂ) (A (-t)) = A t := realWeighted_conj μ d (fun x => (ρ x).re) t
    have hB : (starRingEnd ℂ) (B (-t)) = B t := realWeighted_conj μ d (fun x => (ρ x).im) t
    rw [hA,hB] at h
    linear_combination h
  have hA1 (t : ℝ) : A t = 1 := by linear_combination (hplus t+hminus t)/2
  have hB0 (t : ℝ) : B t = 0 := by
    have h := hplus t
    rw [hA1 t] at h
    have hzero : I*B t = 0 := by linear_combination h
    exact (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
  have hre := realWeighted_unique μ d (fun x => (ρ x).re) true C hC hdm
    (Complex.continuous_re.measurable.comp hρm) (fun x => (Complex.abs_re_le_norm _).trans (hρ x))
    (fun t => by simpa using hA1 t) F D hD hFm hF
  have him := realWeighted_unique μ d (fun x => (ρ x).im) false C hC hdm
    (Complex.continuous_im.measurable.comp hρm) (fun x => (Complex.abs_im_le_norm _).trans (hρ x))
    (fun t => by simpa using hB0 t) F D hD hFm hF
  rw [complexWeighted_split μ d ρ F C D hC hdm hρm hFm hρ hF, hre, him]
  simp

theorem χ_sub (t x y : ℝ) : χ t (x-y) = χ t x * (starRingEnd ℂ) (χ t y) := by
  have hc : (starRingEnd ℂ) (χ t y) = χ (-t) y := by simpa only [neg_neg] using χ_conj (-t) y
  rw [hc]
  unfold χ
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem χ_add_time (t s x : ℝ) : χ (t+s) x = χ t x*χ s x := by
  unfold χ
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

section RealSpectral
variable (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- The integral `∫ θ x * χ t x * w x ∂ν`. -/
def maskedFourier (θ w : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x, θ x * χ t x*w x ∂ν

/-- The product `θ x * conj (θ y)`. -/
def pairWeight (θ : ℝ → ℂ) (xy : ℝ × ℝ) : ℂ :=
  θ xy.1 * (starRingEnd ℂ) (θ xy.2)

/-- The difference of the two coordinates of a pair. -/
def difference (xy : ℝ × ℝ) : ℝ := xy.1-xy.2

theorem fourier_pair_identity (θ w : ℝ → ℂ) (t : ℝ) :
    (∫ xy : ℝ × ℝ, pairWeight θ xy * χ t (difference xy) *
      (w xy.1 * (starRingEnd ℂ) (w xy.2)) ∂ν.prod ν) =
      (‖maskedFourier ν θ w t‖^2:ℝ) := by
  let F : ℝ → ℂ := fun x => θ x*χ t x*w x
  have he : (fun xy : ℝ × ℝ => pairWeight θ xy * χ t (difference xy) *
      (w xy.1 * (starRingEnd ℂ) (w xy.2))) =
      fun xy => F xy.1 * (starRingEnd ℂ) (F xy.2) := by
    funext xy
    simp only [F, pairWeight, difference, χ_sub, map_mul]
    ring
  rw [he]
  have hp : (∫ xy : ℝ × ℝ, F xy.1 * (starRingEnd ℂ) (F xy.2) ∂ν.prod ν) =
      (∫ x, F x ∂ν) * ∫ y, (starRingEnd ℂ) (F y) ∂ν :=
    integral_prod_mul F (fun y => (starRingEnd ℂ) (F y))
  rw [hp, integral_conj]
  change maskedFourier ν θ w t * (starRingEnd ℂ) (maskedFourier ν θ w t) = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem reflected_unitary_multiplier (θ : ℝ → ℂ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ t, ‖maskedFourier ν θ (fun _ => 1) t‖ = 1)
    (F : ℝ → ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hFm : Measurable F) (hF : ∀ x, ‖F x‖ ≤ D) :
    (∫ xy : ℝ × ℝ, pairWeight θ xy * F (difference xy) ∂ν.prod ν) = F 0 := by
  apply complexWeighted_unique (ν.prod ν) difference (pairWeight θ) 1 (by norm_num)
    (by unfold difference; fun_prop)
    ((hθm.comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (hθm.comp measurable_snd)))
  · intro xy
    unfold pairWeight
    rw [norm_mul, Complex.norm_conj]
    simpa using mul_le_mul (hθ xy.1) (hθ xy.2) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  · intro t
    have he := fourier_pair_identity ν θ (fun _ => 1) t
    simp only [map_one, mul_one, hunit, one_pow, Complex.ofReal_one] at he
    exact he
  · exact hD
  · exact hFm
  · exact hF

section Witness
variable {τ : Type*} [Fintype τ]

/-- The `p`-weighted average of the characters with frequencies `s t`. -/
def witnessMean (p : τ → ℝ) (s : τ → ℝ) : ℝ → ℂ :=
  WeakVarianceCore.vecMean p (fun t => χ (s t))

theorem masked_witness_mean (θ : ℝ → ℂ) (p : τ → ℝ) (s : τ → ℝ) (x : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1) :
    maskedFourier ν θ (witnessMean p s) x =
      WeakVarianceCore.cmean p (fun t => maskedFourier ν θ (fun _ => 1) (x+s t)) := by
  have hm : Measurable (fun y => θ y*χ x y) := hθm.mul (χ_measurable x)
  have hb : ∀ y, ‖θ y*χ x y‖ ≤ 1 := fun y => by rw [norm_mul,χ_norm,mul_one]; exact hθ y
  have he := WeakMeasureCore.mlin_mean ν (fun y => θ y*χ x y) p (fun t => χ (s t))
    hm hb (fun _ => χ_measurable _) (fun _ _ => (χ_norm _ _).le)
  have hf (t : τ) : WeakMeasureCore.mlin ν (fun y => θ y*χ x y) (χ (s t)) =
      maskedFourier ν θ (fun _ => 1) (x+s t) := by
    unfold WeakMeasureCore.mlin maskedFourier
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by
      change θ y*χ x y*χ (s t) y = θ y*χ (x+s t) y*1
      rw [χ_add_time,mul_one]
      ring)
  calc
    maskedFourier ν θ (witnessMean p s) x =
      WeakVarianceCore.cmean p (fun t => WeakMeasureCore.mlin ν (fun y => θ y*χ x y) (χ (s t))) :=
          he
    _ = _ := congrArg (WeakVarianceCore.cmean p) (funext hf)

theorem raw_global_goodness (θ : ℝ → ℂ) (p : τ → ℝ) (s : τ → ℝ) (x V : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hunit : ∀ t, ‖maskedFourier ν θ (fun _ => 1) t‖ = 1)
    (hweak : WeakMeasureCore.mweak ν p (fun t => χ (s t)) V) :
    1-‖maskedFourier ν θ (witnessMean p s) x‖^2 ≤ V := by
  have hm : Measurable (fun y => θ y*χ x y) := hθm.mul (χ_measurable x)
  have hb : ∀ y, ‖θ y*χ x y‖ ≤ 1 := fun y => by rw [norm_mul,χ_norm,mul_one]; exact hθ y
  have he := (WeakMeasureCore.mweak_iff_variance ν p (fun t => χ (s t)) V
    (fun _ => χ_measurable _) (fun _ _ => (χ_norm _ _).le) hp hp1).1 hweak
      (fun y => θ y*χ x y) hm hb
  have heq : (fun t => WeakMeasureCore.mlin ν (fun y => θ y*χ x y) (χ (s t))) =
      fun t => maskedFourier ν θ (fun _ => 1) (x+s t) := by
    funext t
    unfold WeakMeasureCore.mlin maskedFourier
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by
      change θ y*χ x y*χ (s t) y = θ y*χ (x+s t) y*1
      rw [χ_add_time,mul_one]
      ring)
  rw [heq, WeakVarianceCore.variance_second_moment p _ hp1,
    ← masked_witness_mean ν θ p s x hθm hθ] at he
  simpa only [Complex.normSq_eq_norm_sq,hunit,one_pow,mul_one,hp1] using he

theorem witness_covariance_exact (p : τ → ℝ) (s : τ → ℝ) (x y : ℝ) :
    WeakVarianceCore.covResidual p (fun t => χ (s t)) x y =
      witnessMean p s (x-y) - witnessMean p s x * (starRingEnd ℂ) (witnessMean p s y) := by
  rw [WeakVarianceCore.covResidual_center]
  unfold witnessMean WeakVarianceCore.vecMean
  congr 1
  unfold WeakVarianceCore.cmean
  apply Finset.sum_congr rfl
  intro t _
  change (p t:ℂ)*(χ (s t) x*(starRingEnd ℂ) (χ (s t) y)) = (p t:ℂ)*χ (s t) (x-y)
  rw [χ_sub]

theorem witness_covariance_bound (p : τ → ℝ) (s : τ → ℝ) (κ M : ℝ)
    (hκ : 0 ≤ κ) (hM : ν.real Set.univ ≤ M)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hweak : WeakMeasureCore.mweak ν p (fun t => χ (s t)) (κ ^ 2)) :
    (∫ xy : ℝ × ℝ,
      ‖witnessMean p s (xy.1-xy.2) -
        witnessMean p s xy.1 * (starRingEnd ℂ) (witnessMean p s xy.2)‖
      ∂ν.prod ν) ≤ M*κ := by
  simpa only [witness_covariance_exact] using
    WeakMeasureCore.measure_polar_pair ν p (fun t => χ (s t)) κ M hκ hM hp hp1
      (fun _ => χ_measurable _) (fun _ _ => (χ_norm _ _).le) hweak

end Witness
end RealSpectral
end FourierMeasureTransfer


end
end FourierBank
