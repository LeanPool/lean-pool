/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.NativeErrors
public import LeanPool.SchrodingerPoissonConvergence.Synthesis
public import LeanPool.SchrodingerPoissonConvergence.Adiabatic
public import LeanPool.SchrodingerPoissonConvergence.InfraredControl

/-! # Conditional slow-time bounds for one exact native history -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex MeasureTheory Filter Stage1Native.SharedAction
noncomputable section

private theorem symbol_nonneg (k : Momentum) : 0 ≤ regulatorSymbol k :=
  LeanDirac.c19_transport_symbol_nonnegative k

private theorem symbol_measurable (eps : ℝ) :
    Measurable (fun k : Momentum => regulatorSymbol (eps • k)) := by
  unfold regulatorSymbol Stage1Native.V2.c19TransportSymbol Stage1Native.V2.c19Character
    Stage1Native.V2.c19PhaseAngle
  fun_prop

private def modalTrace (eps h m : ℝ) (k : Momentum) : ℂ :=
  2 - ((h ^ 2 * (m + regulatorSymbol (eps • k)) : ℝ) : ℂ)

private def response (eps h m : ℝ) (f : ℕ → Momentum → ℂ) : ℕ → Momentum → ℂ
  | 0 => 0
  | 1 => 0
  | n + 2 => fun k =>
    modalTrace eps h m k * response eps h m f (n + 1) k - response eps h m f n k + f n k

private theorem symbol_stable {h m : ℝ} (hh : 0 < h) (hhmax : h ≤ 1 / 16)
    (hm : m ≤ 361) (k : Momentum) : h ^ 2 * (m + regulatorSymbol k) ≤ 2 := by
  have hsum : m + regulatorSymbol k ≤ 457 := by linarith [regulator_symbol_upper k]
  calc
    _ ≤ h ^ 2 * 457 := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ 2 := by linarith [pow_le_pow_left₀ hh.le hhmax 2]

private theorem response_integrable (eps : ℝ) {h m : ℝ} (hh : 0 < h) (hhmax : h ≤ 1 / 16)
    (hm0 : 0 ≤ m) (hm : m ≤ 361) {f : ℕ → Momentum → ℂ}
    (hf : ∀ j, Integrable (f j) (spectrumMeasure eps)) (n : ℕ) :
    Integrable (response eps h m f n) (spectrumMeasure eps) := by
  have htrace : Measurable (modalTrace eps h m) := by
    have hs := symbol_measurable eps
    unfold modalTrace
    fun_prop
  have hbound : ∀ᵐ k ∂spectrumMeasure eps, ‖modalTrace eps h m k‖ ≤ 2 :=
    Eventually.of_forall fun k => by
      have H : 0 ≤ h ^ 2 * (m + regulatorSymbol (eps • k)) :=
        mul_nonneg (sq_nonneg _) (add_nonneg hm0 (symbol_nonneg _))
      have hst := symbol_stable hh hhmax hm (eps • k)
      rw [modalTrace, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
  induction n using Nat.twoStepInduction with
  | zero => exact integrable_zero _ _ _
  | one => exact integrable_zero _ _ _
  | more n ih0 ih1 =>
    rw [response]
    exact ((ih1.bdd_mul htrace.aestronglyMeasurable hbound).sub ih0).add (hf n)

/-- An exact linear row with Fourier-represented forcing is the synthesis
of its unique zero-data driven modes. This is an equality to the original
lattice row, without a band projection or an extra initial datum. -/
private theorem driven_readout_eq (eps : ℝ) {h m : ℝ} (hh : 0 < h) (hhmax : h ≤ 1 / 16)
    (hm0 : 0 ≤ m) (hm : m ≤ 361) {u : ℕ → Profile CubicSite} {f : ℕ → Momentum → ℂ}
    (hf : ∀ j, Integrable (f j) (spectrumMeasure eps))
    (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (n : ℕ) (evolves : ∀ j < n, ∀ i, u (j + 2) i = 2 * u (j + 1) i - u j i +
      (h : ℂ) ^ 2 * (stencil infiniteC19 (u (j + 1)) i - (m : ℂ) * u (j + 1) i) +
      synthesize eps (f j) i) :
    u n = synthesize eps (response eps h m f n) := by
  have hInt := response_integrable eps hh hhmax hm0 hm hf
  induction n using Nat.twoStepInduction with
  | zero => rw [hu0]; funext i; simp [synthesize, response]
  | one => rw [hu1]; funext i; simp [synthesize, response]
  | more n ih0 ih1 =>
    have ih0' := ih0 (fun j hj => evolves j (by omega))
    have ih1' := ih1 (fun j hj => evolves j (by omega))
    let a := response eps h m f (n + 1)
    let b := response eps h m f n
    have ha : Integrable a (spectrumMeasure eps) := hInt (n + 1)
    have hb : Integrable b (spectrumMeasure eps) := hInt n
    have hsym : Integrable (fun k => -(regulatorSymbol (eps • k) : ℂ) * a k)
        (spectrumMeasure eps) := by
      refine ha.bdd_mul (c := 96) ((Complex.continuous_ofReal.measurable.comp
        (symbol_measurable eps)).neg.aestronglyMeasurable)
        ?_
      exact Eventually.of_forall fun k => by
        change ‖ - (regulatorSymbol (eps • k) : ℂ)‖ ≤ 96
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (symbol_nonneg _)]
        exact regulator_symbol_upper _
    have hsplit : response eps h m f (n + 2) = fun k =>
      (2 * a k - b k) + (h : ℂ) ^ 2 * (-(regulatorSymbol (eps • k) : ℂ) * a k -
        (m : ℂ) * a k) + f n k := by
      funext k
      rw [response]
      unfold modalTrace a b
      push_cast
      ring
    funext i
    rw [evolves n (by omega) i, ih0', ih1', hsplit]
    have hfirst : Integrable (fun k => 2 * a k - b k) (spectrumMeasure eps) :=
      (ha.const_mul 2).sub hb
    have hsecond : Integrable
        (fun k => (h : ℂ) ^ 2 * (-(regulatorSymbol (eps • k) : ℂ) * a k - (m : ℂ) * a k))
        (spectrumMeasure eps) := (hsym.sub (ha.const_mul (m : ℂ))).const_mul ((h : ℂ) ^ 2)
    have hsum : Integrable
        (fun k => (2 * a k - b k) +
          (h : ℂ) ^ 2 * (-(regulatorSymbol (eps • k) : ℂ) * a k - (m : ℂ) * a k))
        (spectrumMeasure eps) := hfirst.add hsecond
    rw [synthesize_add eps hsum (hf n), synthesize_add eps hfirst hsecond]
    rw [synthesize_sub eps (ha.const_mul 2) hb, synthesize_scale,
      synthesize_scale, synthesize_sub eps hsym (ha.const_mul (m : ℂ)),
      synthesize_scale, ← stencil_synthesize eps ha]

private theorem matter_mode_error {h eps T M : ℝ}
    (hh : 0 < h) (hhmax : h ≤ 1 / 16) (he : 0 < eps) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (k : Momentum) {u f : ℕ → ℂ}
    (evolves : ∀ j, u (j + 2) = modalTrace eps h 361 k * u (j + 1) - u j + f j)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hf : ∀ j, ‖f j‖ ≤ h ^ 2 * eps ^ 4 * (eps ^ 2 + h ^ 2) * M)
    {n : ℕ} (ht : (n : ℝ) * h * eps ^ 2 ≤ T) :
    ‖u n‖ / eps ^ 2 ≤ (2 * T * (eps ^ 2 + h ^ 2) / 19) * M := by
  let K := 361 + regulatorSymbol (eps • k)
  have hK : 0 < K := by dsimp [K]; linarith [symbol_nonneg (eps • k)]
  have hstable : h ^ 2 * ((1 : ℝ) ^ 2 * K) ≤ 2 := by
    simpa [K] using symbol_stable hh hhmax (le_refl (361 : ℝ)) (eps • k)
  have hstep : (n : ℝ) * h * (1 : ℝ) ^ 2 ≤ T / eps ^ 2 := by
    simpa using (le_div_iff₀ (sq_pos_of_pos he)).2 ht
  have hs : (19 : ℝ) ≤ Real.sqrt K := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hK.le]
    dsimp [K]
    linarith [symbol_nonneg (eps • k)]
  have hfb : ∀ j, ‖f j‖ ≤ h ^ 2 * (1 : ℝ) ^ 6 * (eps ^ 4 * (eps ^ 2 + h ^ 2) * M) := by
    intro j
    exact (hf j).trans_eq (by ring)
  have hb := regulator_mode_slow_time hh (by norm_num : (0 : ℝ) < 1) hK hstable
    (by simpa [K, modalTrace] using evolves) hu0 hu1 (by positivity) hfb hstep
  simp only [one_pow, div_one, mul_one] at hb
  calc
    _ ≤ (2 * (T / eps ^ 2) * (eps ^ 4 * (eps ^ 2 + h ^ 2) * M) / Real.sqrt K) / eps ^ 2 :=
      div_le_div_of_nonneg_right hb (sq_nonneg _)
    _ = (2 * T * (eps ^ 2 + h ^ 2) * M) / Real.sqrt K := by field_simp
    _ ≤ (2 * T * (eps ^ 2 + h ^ 2) * M) / 19 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hs
    _ = _ := by ring

/-- Start the free native evolution from the two comparison layers. Any
later difference is generated by the action and the comparison defects. -/
def preparedNativeHistory (h : ℝ) (ref : History) : History :=
  polarizedHistory h (ref 0).1 (ref 0).2 (ref 1).1 (ref 1).2

private def windowInput (n : ℕ) (f : ℕ → Momentum → ℂ) (j : ℕ) : Momentum → ℂ :=
  if j ≤ n then f j else 0

private theorem window_input_integrable {eps : ℝ} {n : ℕ} {f : ℕ → Momentum → ℂ}
    (hf : ∀ j ≤ n, Integrable (f j) (spectrumMeasure eps)) (j : ℕ) :
    Integrable (windowInput n f j) (spectrumMeasure eps) := by
  by_cases hj : j ≤ n
  · simpa [windowInput, hj] using hf j hj
  · rw [windowInput, ite_eq_right hj]
    exact integrable_zero _ _ _

private theorem normalized_readout (eps : ℝ) (he : 0 < eps) (f : Momentum → ℂ) (i : CubicSite) :
    ‖synthesize eps f i‖ / eps ^ 2 =
      ‖∫ k in frequencyCube eps, fourierPhase eps i k * (f k / (eps : ℂ) ^ 2)‖ := by
  have hnorm : ‖(eps : ℂ) ^ 2‖ = eps ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]
  rw [← hnorm, ← norm_div, ← synthesize_div]
  rfl

private theorem matter_synthesis_error {h eps T : ℝ}
    (hh : 0 < h) (hhmax : h ≤ 1 / 16) (he : 0 < eps) (hT : 0 ≤ T)
    (f : ℕ → Momentum → ℂ) (M : Momentum → ℝ) (i : CubicSite)
    (hM : ∀ k, 0 ≤ M k) (hint : Integrable M)
    (hf : ∀ k ∈ frequencyCube eps, ∀ j, ‖f j k‖ ≤ h ^ 2 * eps ^ 4 * (eps ^ 2 + h ^ 2) * M k)
    {n : ℕ} (ht : (n : ℝ) * h * eps ^ 2 ≤ T) :
    ‖synthesize eps (response eps h 361 f n) i‖ / eps ^ 2 ≤
      (2 * T * (eps ^ 2 + h ^ 2) / 19) * ∫ k, M k := by
  let a := 2 * T * (eps ^ 2 + h ^ 2) / 19
  have hrest : spectrumMeasure eps ≤ volume := Measure.restrict_le_self
  have hmajor : Integrable M (spectrumMeasure eps) := hint.mono_measure hrest
  have hpts : ∀ᵐ k ∂spectrumMeasure eps,
      ‖fourierPhase eps i k * response eps h 361 f n k‖ ≤ (eps ^ 2 * a) * M k := by
    filter_upwards [ae_restrict_mem
      (show MeasurableSet (frequencyCube eps) from
        (isClosed_le continuous_norm continuous_const).measurableSet)] with k hk
    rw [norm_mul, fourier_phase_norm, one_mul]
    have hb := matter_mode_error hh hhmax he hT (hM k) k
      (u := fun j => response eps h 361 f j k) (f := fun j => f j k)
      (fun _ => rfl) rfl rfl (hf k hk) ht
    convert (div_le_iff₀ (sq_pos_of_pos he)).1 hb using 1
    dsimp [a]
    ring
  apply (div_le_iff₀ (sq_pos_of_pos he)).2
  change ‖synthesize eps (response eps h 361 f n) i‖ ≤ a * (∫ k, M k) * eps ^ 2
  calc
    _ ≤ ∫ k, (eps ^ 2 * a) * M k ∂spectrumMeasure eps :=
      norm_integral_le_of_norm_le (hmajor.const_mul (eps ^ 2 * a)) hpts
    _ = (eps ^ 2 * a) * ∫ k, M k ∂spectrumMeasure eps := integral_const_mul _ _
    _ ≤ (eps ^ 2 * a) * ∫ k, M k :=
      mul_le_mul_of_nonneg_left
        (integral_mono_measure hrest (Eventually.of_forall hM) hint)
        (by dsimp [a]; positivity)
    _ = _ := by ring

/-- Conditional stability of both fields in a single, freely evolved
v40.5 history over the full slow-time interval. The spectral data are for
the **inputs** of the two exact error rows, including their nonlinear
force differences. They are not spectral data assumed for the errors
themselves, nor imposed forcing in the native update. -/
theorem live_joint_spectral_slow_time {h eps T : ℝ}
    (hh : 0 < h) (hhmax : h ≤ 1 / 16) (he : 0 < eps) (hT : 0 ≤ T)
    (ref : History) {n : ℕ} (ht : (n : ℝ) * h * eps ^ 2 ≤ T)
    (pInput cInput : ℕ → Momentum → ℂ) (Mp Mc : Momentum → ℝ)
    (hMp : ∀ k, 0 ≤ Mp k) (hMc : ∀ k, 0 ≤ Mc k)
    (hpMajor : Integrable Mp) (hcMajor : Integrable (fun k => Mc k / ‖k‖))
    (hpInt : ∀ j ≤ n, Integrable (pInput j) (spectrumMeasure eps))
    (hcInt : ∀ j ≤ n, Integrable (cInput j) (spectrumMeasure eps))
    (hpSource : ∀ j ≤ n, ∀ i, synthesize eps (pInput j) i =
      matterErrorInput h (preparedNativeHistory h ref) ref j i)
    (hcSource : ∀ j ≤ n, ∀ i, synthesize eps (cInput j) i =
      regulatorErrorInput h (preparedNativeHistory h ref) ref j i)
    (hpBound : ∀ k ∈ frequencyCube eps, ∀ j ≤ n,
      ‖pInput j k‖ ≤ h ^ 2 * eps ^ 4 * (eps ^ 2 + h ^ 2) * Mp k)
    (hcBound : ∀ k ∈ frequencyCube eps, ∀ j ≤ n,
      ‖cInput j k‖ ≤ h ^ 2 * eps ^ 6 * Mc k) (i : CubicSite) :
    let live := preparedNativeHistory h ref
    ‖(live n).1 i - (ref n).1 i‖ / eps ^ 2 ≤
      (2 * T * (eps ^ 2 + h ^ 2) / 19) * ∫ k, Mp k ∧
    ‖(live n).2 i - (ref n).2 i‖ / eps ^ 2 ≤
      2 * T * Real.pi * eps * ∫ k, Mc k / ‖k‖ := by
  let live := preparedNativeHistory h ref
  let P : ℕ → Profile CubicSite := fun j x => (live j).1 x - (ref j).1 x
  let C : ℕ → Profile CubicSite := fun j x => (live j).2 x - (ref j).2 x
  have step (j : ℕ) (x : CubicSite) :=
    live_error_updates h (ref 0).1 (ref 0).2 (ref 1).1 (ref 1).2 ref j x
  have hP0 : P 0 = 0 := by funext x; simp [P, live, preparedNativeHistory, polarizedHistory]
  have hP1 : P 1 = 0 := by funext x; simp [P, live, preparedNativeHistory, polarizedHistory]
  have hC0 : C 0 = 0 := by funext x; simp [C, live, preparedNativeHistory, polarizedHistory]
  have hC1 : C 1 = 0 := by funext x; simp [C, live, preparedNativeHistory, polarizedHistory]
  have hpb : ∀ k ∈ frequencyCube eps, ∀ j,
      ‖windowInput n pInput j k‖ ≤ h ^ 2 * eps ^ 4 * (eps ^ 2 + h ^ 2) * Mp k := by
    intro k hk j
    by_cases hj : j ≤ n
    · simpa [windowInput, hj] using hpBound k hk j hj
    · simp only [windowInput, ite_eq_right hj, Pi.zero_apply, norm_zero]
      have hMk := hMp k
      positivity
  have hcb : ∀ k ∈ frequencyCube eps, ∀ j,
      ‖windowInput n cInput j k‖ ≤ h ^ 2 * eps ^ 6 * Mc k := by
    intro k hk j
    by_cases hj : j ≤ n
    · simpa [windowInput, hj] using hcBound k hk j hj
    · simp only [windowInput, ite_eq_right hj, Pi.zero_apply, norm_zero]
      have hMk := hMc k
      positivity
  have hP := driven_readout_eq eps hh hhmax (by norm_num : (0 : ℝ) ≤ 361)
    (le_refl 361) (window_input_integrable hpInt) hP0 hP1 n (fun j hj x => by
      rw [windowInput, ite_eq_left hj.le, hpSource j hj.le]
      exact (step j x).1)
  have hC := driven_readout_eq eps hh hhmax (le_refl (0 : ℝ)) (by norm_num)
    (window_input_integrable hcInt) hC0 hC1 n (fun j hj x => by
      have hrec := (step j x).2
      rw [windowInput, ite_eq_left hj.le, hcSource j hj.le]
      simpa [C, live, preparedNativeHistory] using hrec)
  change ‖P n i‖ / eps ^ 2 ≤ _ ∧ ‖C n i‖ / eps ^ 2 ≤ _
  rw [hP, hC]
  refine ⟨matter_synthesis_error hh hhmax he hT _ Mp i hMp hpMajor hpb ht, ?_⟩
  have hs := regulator_synthesis_slow_time hh hhmax he hT
    (fun k j => response eps h 0 (windowInput n cInput) j k) (fun k j => windowInput n cInput j k)
    Mc (fourierPhase eps i) hMc (fourier_phase_norm eps i) hcMajor
    (fun k _ j => by simp [response, modalTrace]) (fun _ => rfl) (fun _ => rfl) hcb ht
  rw [normalized_readout eps he]
  exact hs

/-- Select only the two initial regulator layers from the instantaneous
Poisson response. All later layers come from the original action. -/
def poissonPreparedHistory (h : ℝ) (s0 s1 : Finset CubicSite)
    (p0 p1 : Profile CubicSite) : History :=
  polarizedHistory h p0 (instantaneousRegulator s0 p0) p1 (instantaneousRegulator s1 p1)

private theorem poissonPrepared_readout {h eps : ℝ}
    (hh : 0 < h) (hhmax : h ≤ 1 / 16)
    {s0 s1 : Finset CubicSite} {p0 p1 : Profile CubicSite}
    (h0 : ∀ i ∉ s0, p0 i = 0) (h1 : ∀ i ∉ s1, p1 i = 0)
    (n : ℕ) (f : ℕ → Momentum → ℂ)
    (hInt : ∀ j ≤ n, Integrable (f j) (spectrumMeasure eps))
    (hload : ∀ j ≤ n, ∀ x,
      let live := poissonPreparedHistory h s0 s1 p0 p1
      let Q := fun l => instantaneousRegulator (matterSupport s0 s1 l) (live l).1
      synthesize eps (f j) x =
        (h : ℂ) ^ 2 * regulatorSourceCorrection (live (j + 1)).1 (live (j + 1)).2 x -
        centerDifference (fun l => Q l x) j)
    (i : CubicSite) :
    let live := poissonPreparedHistory h s0 s1 p0 p1
    let Q := fun j => instantaneousRegulator (matterSupport s0 s1 j) (live j).1
    (live n).2 i - Q n i = synthesize eps (response eps h 0 (windowInput n f) n) i := by
  let live := poissonPreparedHistory h s0 s1 p0 p1
  let Q := fun j => instantaneousRegulator (matterSupport s0 s1 j) (live j).1
  let C : ℕ → Profile CubicSite := fun j x => (live j).2 x - Q j x
  let F := windowInput n f
  have hC0 : C 0 = 0 := by
    funext x
    simp [C, Q, live, poissonPreparedHistory, polarizedHistory, matterSupport]
  have hC1 : C 1 = 0 := by
    funext x
    simp [C, Q, live, poissonPreparedHistory, polarizedHistory, matterSupport]
  have hC := driven_readout_eq eps hh hhmax (le_refl (0 : ℝ)) (by norm_num)
    (window_input_integrable hInt) hC0 hC1 n (f := F) (fun j hj x => by
      have hrow := live_regulator_poisson_remainder h (instantaneousRegulator s0 p0)
        (instantaneousRegulator s1 p1) h0 h1 j x
      change centerDifference (fun l => C l x) j =
        (h : ℂ) ^ 2 * stencil infiniteC19 (C (j + 1)) x +
        (h : ℂ) ^ 2 * regulatorSourceCorrection (live (j + 1)).1 (live (j + 1)).2 x -
        centerDifference (fun l => Q l x) j at hrow
      have hinput := hload j hj.le x
      change synthesize eps (f j) x =
        (h : ℂ) ^ 2 * regulatorSourceCorrection (live (j + 1)).1 (live (j + 1)).2 x -
        centerDifference (fun l => Q l x) j at hinput
      rw [show F j = f j by simp [F, windowInput, hj.le]]
      simp only [ofReal_zero, zero_mul, sub_zero]
      unfold centerDifference at hrow hinput
      linear_combination hrow - hinput)
  exact congrFun hC i

/-- If the remaining native χ forcing has the stated spectral variation,
the dynamically evolving regulator tracks the instantaneous Poisson
response of its own matter field with order ε² scaled error. The initial
data and the leading source cancellation are certified on this history. -/
theorem poisson_prepared_regulator_adiabatic {h eps : ℝ}
    (hh : 0 < h) (hhmax : h ≤ 1 / 16) (he : 0 < eps)
    {s0 s1 : Finset CubicSite} {p0 p1 : Profile CubicSite}
    (h0 : ∀ i ∉ s0, p0 i = 0) (h1 : ∀ i ∉ s1, p1 i = 0)
    (n : ℕ) (f : ℕ → Momentum → ℂ) (M : Momentum → ℝ)
    (hM : ∀ k, 0 ≤ M k) (hint : Integrable (fun k => M k / ‖k‖ ^ 2))
    (hInt : ∀ j ≤ n, Integrable (f j) (spectrumMeasure eps))
    (hload : ∀ j ≤ n, ∀ x,
      let live := poissonPreparedHistory h s0 s1 p0 p1
      let Q := fun l => instantaneousRegulator (matterSupport s0 s1 l) (live l).1
      synthesize eps (f j) x =
        (h : ℂ) ^ 2 * regulatorSourceCorrection (live (j + 1)).1 (live (j + 1)).2 x -
        centerDifference (fun l => Q l x) j)
    (hvar : ∀ k ∈ frequencyCube eps,
      ‖f 0 k‖ + ‖f n k‖ + inputVariation (fun j => f j k) n ≤ h ^ 2 * eps ^ 6 * M k)
    (i : CubicSite) :
    let live := poissonPreparedHistory h s0 s1 p0 p1
    let Q := fun j => instantaneousRegulator (matterSupport s0 s1 j) (live j).1
    ‖(live n).2 i - Q n i‖ / eps ^ 2 ≤ 2 * Real.pi ^ 2 * eps ^ 2 * ∫ k, M k / ‖k‖ ^ 2 := by
  let F := windowInput n f
  have hvariation (k : Momentum) :
      inputVariation (fun j => F j k) n = inputVariation (fun j => f j k) n := by
    unfold inputVariation
    apply Finset.sum_congr rfl
    intro j hj
    have h : j < n := Finset.mem_range.mp hj
    simp [F, windowInput, h.le, show j + 1 ≤ n by omega]
  dsimp only
  rw [poissonPrepared_readout hh hhmax h0 h1 n f hInt hload i, normalized_readout eps he]
  apply regulator_synthesis_adiabatic hh hhmax he
    (fun k j => response eps h 0 F j k) (fun k j => F j k) M (fourierPhase eps i)
    hM (fourier_phase_norm eps i) hint (fun k _ j => by simp [response, modalTrace])
    (fun _ => rfl) (fun _ => rfl) n
  intro k hk
  rw [hvariation k, show F 0 = f 0 by simp [F, windowInput],
    show F n = f n by simp [F, windowInput]]
  exact hvar k hk

/-- Close the low-frequency response on the exact Poisson-prepared
history under an L¹ envelope for the actual remainder load. This weaker
hypothesis allows an integrable inverse-square pole. -/
theorem poisson_prepared_regulator_integrable_source {h eps T : ℝ}
    (hh : 0 < h) (hhmax : h ≤ 1 / 16) (he : 0 < eps) (hT : 0 ≤ T)
    {s0 s1 : Finset CubicSite} {p0 p1 : Profile CubicSite}
    (h0 : ∀ i ∉ s0, p0 i = 0) (h1 : ∀ i ∉ s1, p1 i = 0)
    (n : ℕ) (ht : (n : ℝ) * h * eps ^ 2 ≤ T) (f : ℕ → Momentum → ℂ) (M : Momentum → ℝ)
    (hM : ∀ k, 0 ≤ M k) (hint : Integrable M)
    (hInt : ∀ j ≤ n, Integrable (f j) (spectrumMeasure eps))
    (hload : ∀ j ≤ n, ∀ x,
      let live := poissonPreparedHistory h s0 s1 p0 p1
      let Q := fun l => instantaneousRegulator (matterSupport s0 s1 l) (live l).1
      synthesize eps (f j) x =
        (h : ℂ) ^ 2 * regulatorSourceCorrection (live (j + 1)).1 (live (j + 1)).2 x -
        centerDifference (fun l => Q l x) j)
    (hbound : ∀ k ∈ frequencyCube eps, ∀ j ≤ n, ‖f j k‖ ≤ h ^ 2 * eps ^ 6 * M k)
    (i : CubicSite) :
    let live := poissonPreparedHistory h s0 s1 p0 p1
    let Q := fun j => instantaneousRegulator (matterSupport s0 s1 j) (live j).1
    ‖(live n).2 i - Q n i‖ / eps ^ 2 ≤ ∫ k, infraredEnvelope T eps M k := by
  dsimp only
  rw [poissonPrepared_readout hh hhmax h0 h1 n f hInt hload i, normalized_readout eps he]
  let F := windowInput n f
  apply regulator_synthesis_integrable_source hh hhmax he hT
    (fun k j => response eps h 0 F j k) (fun k j => F j k) M (fourierPhase eps i)
    hM (fourier_phase_norm eps i) hint (fun k _ j => by simp [response, modalTrace])
    (fun _ => rfl) (fun _ => rfl) _ ht
  intro k hk j
  by_cases hj : j ≤ n
  · simpa [F, windowInput, hj] using hbound k hk j hj
  · simp only [F, windowInput, ite_eq_right hj, Pi.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (hM k)

end
end C19SchrodingerPoisson
