/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Exponentials
public import LeanPool.SignalProcessingLib.Signals.PeriodicPower
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Continuous-Time Fourier Series (Oppenheim §§ 3.1–3.5)

This module formalizes the Fourier series analysis and synthesis equations for
`T`-periodic continuous-time signals, orthogonality of harmonically related
complex exponentials, Bessel's inequality, $L^2$ best-approximation optimality of
Fourier coefficients, Parseval's power relation, and worked examples (harmonic
cosine and periodic square wave).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace SignalProcessingLib

/-- Fundamental angular frequency `2π / T` for period `T`. -/
noncomputable def ctFundamentalFreq (T : ℝ) : ℝ := 2 * Real.pi / T

/-- `k`-th Fourier series analysis coefficient of a `T`-periodic signal `x`
integrated over `[0, T]` (Oppenheim eq. 3.39). -/
noncomputable def ctFourierCoeff (T : ℝ) (x : CTSignal ℂ) (k : ℤ) : ℂ :=
  ((1 / T : ℝ) : ℂ) *
    ∫ t in (0 : ℝ)..T, x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)

/-- Symmetric `N`-th Fourier partial sum `∑_{|k| ≤ N} a_k e^{j k ω₀ t}`
(Oppenheim eq. 3.38). -/
noncomputable def ctFourierPartialSum (T : ℝ) (a : ℤ → ℂ) (N : ℕ) : CTSignal ℂ :=
  fun t => ∑ k ∈ sites N, a k * ctTone ((k : ℝ) * ctFundamentalFreq T) t

/-- Pointwise convergence of the bi-infinite Fourier series with coefficients
`a` to `x` at every time `t`. -/
def HasCTFourierSeries (T : ℝ) (x : CTSignal ℂ) (a : ℤ → ℂ) : Prop :=
  ∀ t : ℝ, HasSum (fun k : ℤ => a k * ctTone ((k : ℝ) * ctFundamentalFreq T) t) (x t)

/-- Symmetric `[-T/2, T/2)` wrap helper used to construct `T`-periodic waveforms
such as the continuous-time square wave. -/
noncomputable def ctWrapHalf (T t : ℝ) : ℝ :=
  t - T * ↑⌊(t + T / 2) / T⌋

/-- Continuous-time `T`-periodic square wave taking value `1` on
`(-T₁, T₁) + Tℤ` and `0` elsewhere (Oppenheim Example 3.5). -/
noncomputable def ctSquareWave (T T₁ : ℝ) : CTSignal ℂ :=
  fun t => if |ctWrapHalf T t| < T₁ then 1 else 0

lemma continuous_ctTone (ω : ℝ) : Continuous (fun t => ctTone ω t) := by
  unfold ctTone
  fun_prop

lemma continuous_star_ctTone (ω : ℝ) : Continuous (fun t => star (ctTone ω t)) :=
  (continuous_ctTone ω).star

@[simp]
lemma conj_ctTone (ω t : ℝ) : star (ctTone ω t) = ctTone (-ω) t := by
  simp only [ctTone, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [mul_assoc]

lemma ctTone_mul_conj_ctTone (ω₁ ω₂ t : ℝ) :
    ctTone ω₁ t * star (ctTone ω₂ t) = ctTone (ω₁ - ω₂) t := by
  rw [conj_ctTone]
  simp only [ctTone, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp]
lemma ctTone_mul_ctTone_neg (ω₁ ω₂ t : ℝ) :
    ctTone ω₁ t * ctTone (-ω₂) t = ctTone (ω₁ - ω₂) t := by
  simpa using ctTone_mul_conj_ctTone ω₁ ω₂ t

lemma ctTone_neg_eq_conj (ω t : ℝ) : ctTone (-ω) t = star (ctTone ω t) :=
  (conj_ctTone ω t).symm

lemma ctTone_harmonic_periodic (k : ℤ) {T : ℝ} (hT : T ≠ 0) :
    Function.Periodic (ctTone ((k : ℝ) * ctFundamentalFreq T)) T := by
  intro t
  have hω : (k : ℝ) * ctFundamentalFreq T * (t + T) =
      (k : ℝ) * ctFundamentalFreq T * t + (k : ℝ) * (2 * Real.pi) := by
    simp only [ctFundamentalFreq]
    field_simp [hT]
  simp only [ctTone]
  rw [hω, Complex.ofReal_add, add_mul, Complex.exp_add]
  have h2pi : Complex.exp (((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
    have hmul : (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  rw [h2pi, mul_one]

/-- Integral of a single harmonic exponential `e^{j k ω₀ t}` over `[0, T]`. -/
theorem ctTone_period_integral (k : ℤ) {T : ℝ} (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, ctTone ((k : ℝ) * ctFundamentalFreq T) t) =
      if k = 0 then (T : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [ctTone]
  · simp only [hk, ↓reduceIte]
    set ω : ℂ := ((k : ℝ) * ctFundamentalFreq T : ℝ) * Complex.I
    have hω : ω ≠ 0 := by
      have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hf : ctFundamentalFreq T ≠ 0 := by
        simp [ctFundamentalFreq, Real.pi_ne_zero, hT.ne']
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hkR hf)) Complex.I_ne_zero
    have heq : (fun t : ℝ => ctTone ((k : ℝ) * ctFundamentalFreq T) t) =
        fun t : ℝ => Complex.exp (ω * (t : ℂ)) := by
      ext t
      simp only [ctTone, ω]
      congr 1
      push_cast
      ring
    rw [heq, integral_exp_mul_complex hω]
    have hωT : ω * (T : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      simp only [ω, ctFundamentalFreq]
      push_cast
      field_simp [hT.ne']
    rw [hωT]
    simp [Complex.exp_int_mul_two_pi_mul_I]

/-- Orthogonality of harmonic complex exponentials over `[0, T]`:
`(1 / T) ∫₀ᵀ e^{j m ω₀ t} conj(e^{j k ω₀ t}) dt = δ_{m,k}`. -/
theorem ctTone_orthogonality {T : ℝ} (hT : 0 < T) (m k : ℤ) :
    ((1 / T : ℝ) : ℂ) *
      (∫ t in (0 : ℝ)..T,
        ctTone ((m : ℝ) * ctFundamentalFreq T) t *
          star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
      if m = k then 1 else 0 := by
  have heq :
      (fun t : ℝ =>
        ctTone ((m : ℝ) * ctFundamentalFreq T) t *
          star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
      fun t : ℝ => ctTone (((m - k : ℤ) : ℝ) * ctFundamentalFreq T) t := by
    ext t
    rw [ctTone_mul_conj_ctTone]
    congr 1
    push_cast
    ring
  rw [heq, ctTone_period_integral (m - k) hT]
  by_cases hmk : m = k
  · subst hmk
    simp [hT.ne']
  · have hsub : m - k ≠ 0 := sub_ne_zero.mpr hmk
    simp [hmk, hsub]

/-- For a `T`-periodic signal `x`, the Fourier coefficient integral can be
taken over any interval `[t₀, t₀ + T]` of length `T`. -/
theorem ctFourierCoeff_interval_shift {T : ℝ} (hT : T ≠ 0) {x : CTSignal ℂ}
    (hx : Function.Periodic x T) (k : ℤ) (t₀ : ℝ) :
    ctFourierCoeff T x k =
      ((1 / T : ℝ) : ℂ) *
        ∫ t in t₀..t₀ + T, x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t) := by
  have hper : Function.Periodic
      (fun t => x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) T := by
    intro t
    dsimp only
    rw [hx t, (ctTone_harmonic_periodic k hT) t]
  rw [ctFourierCoeff, show ∫ t in (0 : ℝ)..T,
      x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t) =
      ∫ t in t₀..t₀ + T, x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t) from by
    have hshift := hper.intervalIntegral_add_eq 0 t₀
    simpa only [zero_add] using hshift]

/-- Fourier coefficient integral shifted to the symmetric period `[-T/2, T/2]`. -/
theorem ctFourierCoeff_eq_integral_centered {T : ℝ} (hT : T ≠ 0) {x : CTSignal ℂ}
    (hx : Function.Periodic x T) (k : ℤ) :
    ctFourierCoeff T x k =
      ((1 / T : ℝ) : ℂ) *
        ∫ t in (-T / 2)..(T / 2),
          x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t) := by
  have hshift := ctFourierCoeff_interval_shift hT hx k (-T / 2)
  have hend : -T / 2 + T = T / 2 := by ring
  rwa [hend] at hshift

/-- Extracting Fourier coefficients from a finite harmonic linear combination. -/
theorem ctFourierCoeff_finset_sum {T : ℝ} (hT : 0 < T) (s : Finset ℤ)
    (a : ℤ → ℂ) (k : ℤ) :
    ctFourierCoeff T
        (fun t => ∑ m ∈ s, a m * ctTone ((m : ℝ) * ctFundamentalFreq T) t) k =
      if k ∈ s then a k else 0 := by
  unfold ctFourierCoeff
  have hint : ∀ m ∈ s,
      IntervalIntegrable
        (fun t => a m * (ctTone ((m : ℝ) * ctFundamentalFreq T) t *
          star (ctTone ((k : ℝ) * ctFundamentalFreq T) t))) volume 0 T := by
    intro m _
    exact (((continuous_ctTone _).mul (continuous_star_ctTone _)).const_mul _).intervalIntegrable
      0 T
  have hmul_sum :
      (fun t => (∑ m ∈ s, a m * ctTone ((m : ℝ) * ctFundamentalFreq T) t) *
        star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
      fun t => ∑ m ∈ s, a m * (ctTone ((m : ℝ) * ctFundamentalFreq T) t *
        star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) := by
    ext t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hmul_sum, intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  have hterm : ∀ m ∈ s,
      ((1 / T : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..T,
          a m * (ctTone ((m : ℝ) * ctFundamentalFreq T) t *
            star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
      if m = k then a k else 0 := by
    intro m _
    rw [intervalIntegral.integral_const_mul]
    have hcomm :
        ((1 / T : ℝ) : ℂ) *
          (a m * ∫ t in (0 : ℝ)..T,
            ctTone ((m : ℝ) * ctFundamentalFreq T) t *
              star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
        a m * (((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T,
          ctTone ((m : ℝ) * ctFundamentalFreq T) t *
            star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) := by ring
    rw [hcomm, ctTone_orthogonality hT m k]
    by_cases hmk : m = k <;> simp [hmk]
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.sum_ite_eq']

/-- Fourier coefficients of the `N`-th partial sum equal `a k` for `|k| ≤ N`
and `0` otherwise. -/
@[simp]
theorem ctFourierCoeff_partialSum {T : ℝ} (hT : 0 < T) (a : ℤ → ℂ) (N : ℕ) (k : ℤ) :
    ctFourierCoeff T (ctFourierPartialSum T a N) k = if k ∈ sites N then a k else 0 :=
  ctFourierCoeff_finset_sum hT (sites N) a k

lemma tendsto_sites_atTop : Tendsto sites atTop (atTop : Filter (Finset ℤ)) := by
  refine Filter.tendsto_atTop_atTop.mpr fun s => ⟨s.sup Int.natAbs, fun M hM k hk => ?_⟩
  have hk_abs : k.natAbs ≤ M := (Finset.le_sup (f := Int.natAbs) hk).trans hM
  have hk_le : -(M : ℤ) ≤ k ∧ k ≤ (M : ℤ) := by omega
  exact Finset.mem_Icc.mpr hk_le

lemma hasSum_tendsto_sites {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℤ → α} {L : α} (hf : HasSum f L) :
    Tendsto (fun N : ℕ => ∑ k ∈ sites N, f k) atTop (𝓝 L) := by
  change Tendsto (fun u : Finset ℤ => ∑ k ∈ u, f k) atTop (𝓝 L) at hf
  exact hf.comp tendsto_sites_atTop

/-- Pointwise Fourier series convergence implies convergence of the symmetric
partial sums `ctFourierPartialSum T a N t → x t`. -/
theorem hasCTFourierSeries_tendsto_partialSum {T : ℝ} {x : CTSignal ℂ} {a : ℤ → ℂ}
    (hx : HasCTFourierSeries T x a) (t : ℝ) :
    Tendsto (fun N => ctFourierPartialSum T a N t) atTop (𝓝 (x t)) :=
  hasSum_tendsto_sites (hx t)

/-- Term-by-term integration under `Summable (fun k => ‖a k‖)` recovers the
Fourier coefficients `ctFourierCoeff T x k = a k`. -/
theorem ctFourierCoeff_of_summable {T : ℝ} (hT : 0 < T) {x : CTSignal ℂ} {a : ℤ → ℂ}
    (ha : Summable (fun k => ‖a k‖)) (hx : HasCTFourierSeries T x a) (k : ℤ) :
    ctFourierCoeff T x k = a k := by
  let F : ℤ → ℝ → ℂ := fun m t =>
    (a m * ctTone ((m : ℝ) * ctFundamentalFreq T) t) *
      star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)
  have hF_meas : ∀ m, AEStronglyMeasurable (F m) (volume.restrict (Set.uIoc 0 T)) := by
    intro m
    exact (((continuous_ctTone _).const_mul (a m)).mul
      (continuous_star_ctTone _)).aestronglyMeasurable
  have hbound : ∀ m, ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ‖F m t‖ ≤ ‖a m‖ := by
    intro m
    refine ae_of_all _ fun t _ => ?_
    change ‖(a m * ctTone ((m : ℝ) * ctFundamentalFreq T) t) *
      star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)‖ ≤ ‖a m‖
    rw [norm_mul, norm_mul, norm_star, ctTone_norm, ctTone_norm]
    simp
  have hbound_sum : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → Summable (fun m => ‖a m‖) :=
    ae_of_all _ fun _ _ => ha
  have hbound_int : IntervalIntegrable (fun _ : ℝ => ∑' m : ℤ, ‖a m‖) volume 0 T :=
    intervalIntegrable_const
  have hlim : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T →
      HasSum (fun m => F m t) (x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) :=
    ae_of_all _ fun t _ => (hx t).mul_right _
  have hsum_int :
      HasSum (fun m : ℤ => ∫ t in (0 : ℝ)..T, F m t)
        (∫ t in (0 : ℝ)..T, x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ => ‖a m‖)
      hF_meas hbound hbound_sum hbound_int hlim
  have hsum_scaled :
      HasSum (fun m : ℤ => ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, F m t)
        (((1 / T : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..T, x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) := by
    have hcm := hsum_int.const_mul ((1 / T : ℝ) : ℂ)
    change Tendsto _ (SummationFilter.unconditional ℤ).filter _
    refine hcm.congr' (Filter.Eventually.of_forall fun u => ?_)
    rw [Finset.mul_sum]
  have hterm : ∀ m : ℤ,
      ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, F m t = if m = k then a k else 0 := by
    intro m
    dsimp only [F]
    have hmul :
        (fun t => a m * ctTone ((m : ℝ) * ctFundamentalFreq T) t *
          star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
        fun t => a m * (ctTone ((m : ℝ) * ctFundamentalFreq T) t *
          star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) := by
      ext t; ring
    rw [hmul, intervalIntegral.integral_const_mul]
    have hcomm :
        ((1 / T : ℝ) : ℂ) *
          (a m * ∫ t in (0 : ℝ)..T,
            ctTone ((m : ℝ) * ctFundamentalFreq T) t *
              star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
        a m * (((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T,
          ctTone ((m : ℝ) * ctFundamentalFreq T) t *
            star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) := by ring
    rw [hcomm, ctTone_orthogonality hT m k]
    by_cases hmk : m = k <;> simp [hmk]
  have hsingle : HasSum (fun m : ℤ => if m = k then a k else 0) (a k) := hasSum_ite_eq k (a k)
  have hsum_eq : HasSum (fun m : ℤ => if m = k then a k else 0) (ctFourierCoeff T x k) := by
    simpa only [ctFourierCoeff, hterm] using hsum_scaled
  exact hsum_eq.unique hsingle

lemma continuous_finset_sum_ctTone (s : Finset ℤ) (c : ℤ → ℂ) (T : ℝ) :
    Continuous (fun t => ∑ k ∈ s, c k * ctTone ((k : ℝ) * ctFundamentalFreq T) t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact ((continuous_ctTone _).const_mul (c k)).add ih

/-- Mean-square approximation error identity over `[0, T]` for any finite set
`s` of harmonic indices and arbitrary trial coefficients `c`:
`(1/T) ∫₀ᵀ ‖x(t) - ∑_{k ∈ s} c_k e^{j k ω₀ t}‖² dt
  = (1/T) E_T(x) - ∑_{k ∈ s} ‖a_k‖² + ∑_{k ∈ s} ‖c_k - a_k‖²`. -/
theorem ctFourier_l2_error_identity {T : ℝ} (hT : 0 < T) {x : CTSignal ℂ}
    (hx : IntervalIntegrable x volume 0 T)
    (hx2 : IntervalIntegrable (fun t => ‖x t‖ ^ 2) volume 0 T)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    (1 / T) *
        ∫ t in (0 : ℝ)..T,
          ‖x t - ∑ k ∈ s, c k * ctTone ((k : ℝ) * ctFundamentalFreq T) t‖ ^ 2 =
      (1 / T) * ctPeriodEnergy x T - ∑ k ∈ s, ‖ctFourierCoeff T x k‖ ^ 2 +
        ∑ k ∈ s, ‖c k - ctFourierCoeff T x k‖ ^ 2 := by
  let p : CTSignal ℂ := fun t => ∑ k ∈ s, c k * ctTone ((k : ℝ) * ctFundamentalFreq T) t
  have hp_cont : Continuous p := continuous_finset_sum_ctTone s c T
  have hp2_int : IntervalIntegrable (fun t => ‖p t‖ ^ 2) volume 0 T :=
    (hp_cont.norm.pow 2).intervalIntegrable 0 T
  have hxp_int : IntervalIntegrable (fun t => x t * star (p t)) volume 0 T :=
    hx.mul_continuousOn hp_cont.star.continuousOn
  have hcross :
      ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, x t * star (p t) =
        ∑ k ∈ s, star (c k) * ctFourierCoeff T x k := by
    have hint_k : ∀ k ∈ s,
        IntervalIntegrable
          (fun t => star (c k) *
            (x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t))) volume 0 T := by
      intro k _
      exact (hx.mul_continuousOn (continuous_star_ctTone _).continuousOn).const_mul _
    have hrew :
        (fun t => x t * star (p t)) =
          fun t => ∑ k ∈ s, star (c k) *
            (x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) := by
      ext t
      simp only [p, star_sum, star_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, intervalIntegral.integral_finsetSum hint_k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
    simp only [ctFourierCoeff]
    ring
  have hp_norm_sq :
      ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, (↑(‖p t‖ ^ 2) : ℂ) =
        ∑ k ∈ s, (↑(‖c k‖ ^ 2) : ℂ) := by
    have hint_k : ∀ k ∈ s,
        IntervalIntegrable
          (fun t => c k * ctTone ((k : ℝ) * ctFundamentalFreq T) t * star (p t)) volume 0 T := by
      intro k _
      exact (((continuous_ctTone _).const_mul (c k)).mul hp_cont.star).intervalIntegrable 0 T
    have hrew :
        (fun t => (↑(‖p t‖ ^ 2) : ℂ)) =
          fun t => ∑ k ∈ s,
            (c k * ctTone ((k : ℝ) * ctFundamentalFreq T) t * star (p t)) := by
      ext t
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm,
        ← Complex.star_def]
      dsimp only [p]
      rw [Finset.sum_mul]
    rw [hrew, intervalIntegral.integral_finsetSum hint_k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hinner :
        ((1 / T : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..T,
            (c k * ctTone ((k : ℝ) * ctFundamentalFreq T) t * star (p t)) =
          c k * star (ctFourierCoeff T p k) := by
      have hc :
          (fun t => c k * ctTone ((k : ℝ) * ctFundamentalFreq T) t * star (p t)) =
            fun t => c k * star (p t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) := by
        ext t
        simp only [star_mul, star_star]
        ring
      rw [hc, intervalIntegral.integral_const_mul]
      have hcomm :
          ((1 / T : ℝ) : ℂ) *
            (c k * ∫ t in (0 : ℝ)..T,
              star (p t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t))) =
          c k * star (((1 / T : ℝ) : ℂ) *
            ∫ t in (0 : ℝ)..T, p t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) := by
        simp only [Complex.star_def]
        rw [intervalIntegral.intervalIntegral_conj]
        simp [mul_comm, mul_left_comm]
      exact hcomm
    rw [hinner, ctFourierCoeff_finset_sum hT s c k]
    simp [hk, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
  have hp2_real : (1 / T) * ∫ t in (0 : ℝ)..T, ‖p t‖ ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 := by
    have hre := congrArg Complex.re hp_norm_sq
    rw [Complex.re_ofReal_mul, intervalIntegral.integral_ofReal] at hre
    simpa only [Complex.ofReal_re, Complex.re_sum] using hre
  have hcross_real :
      (1 / T) * ∫ t in (0 : ℝ)..T, (x t * star (p t)).re =
        ∑ k ∈ s, (star (c k) * ctFourierCoeff T x k).re := by
    have hre := congrArg Complex.re hcross
    have hint_re :
        ∫ t in (0 : ℝ)..T, (x t * star (p t)).re =
          (∫ t in (0 : ℝ)..T, x t * star (p t)).re :=
      intervalIntegral.intervalIntegral_re hxp_int
    rw [Complex.re_ofReal_mul, ← hint_re] at hre
    simpa only [Complex.re_sum] using hre
  have hre_int : IntervalIntegrable (fun t => 2 * (x t * star (p t)).re) volume 0 T :=
    IntervalIntegrable.const_mul
      ⟨Complex.reCLM.integrable_comp hxp_int.1, Complex.reCLM.integrable_comp hxp_int.2⟩ 2
  have hexpand :
      (fun t => ‖x t - p t‖ ^ 2) =
        fun t => ‖x t‖ ^ 2 + ‖p t‖ ^ 2 - 2 * (x t * star (p t)).re := by
    ext t
    have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hnorm (x t - p t), hnorm (x t), hnorm (p t)]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  change (1 / T) * ∫ t in (0 : ℝ)..T, ‖x t - p t‖ ^ 2 = _
  rw [hexpand, intervalIntegral.integral_sub (hx2.add hp2_int) hre_int,
    intervalIntegral.integral_add hx2 hp2_int, intervalIntegral.integral_const_mul]
  rw [mul_sub, mul_add, hp2_real,
    show (1 / T) * (2 * ∫ t in (0 : ℝ)..T, (x t * star (p t)).re) =
        2 * ((1 / T) * ∫ t in (0 : ℝ)..T, (x t * star (p t)).re) by ring,
    hcross_real]
  simp only [ctPeriodEnergy]
  have hcomplete :
      ∑ k ∈ s, ‖c k‖ ^ 2 - 2 * ∑ k ∈ s, (star (c k) * ctFourierCoeff T x k).re =
        ∑ k ∈ s, ‖c k - ctFourierCoeff T x k‖ ^ 2 - ∑ k ∈ s, ‖ctFourierCoeff T x k‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hnorm (c k - ctFourierCoeff T x k), hnorm (c k), hnorm (ctFourierCoeff T x k)]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  linarith

/-- Best-approximation property of Fourier coefficients: no finite linear
combination with the same harmonic frequencies has smaller $L^2$ error. -/
theorem ctFourier_best_approx {T : ℝ} (hT : 0 < T) {x : CTSignal ℂ}
    (hx : IntervalIntegrable x volume 0 T)
    (hx2 : IntervalIntegrable (fun t => ‖x t‖ ^ 2) volume 0 T)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    (1 / T) *
        ∫ t in (0 : ℝ)..T,
          ‖x t - ∑ k ∈ s, ctFourierCoeff T x k * ctTone ((k : ℝ) * ctFundamentalFreq T) t‖ ^ 2 ≤
      (1 / T) *
        ∫ t in (0 : ℝ)..T,
          ‖x t - ∑ k ∈ s, c k * ctTone ((k : ℝ) * ctFundamentalFreq T) t‖ ^ 2 := by
  rw [ctFourier_l2_error_identity hT hx hx2 s (ctFourierCoeff T x),
    ctFourier_l2_error_identity hT hx hx2 s c]
  have hnonneg : 0 ≤ ∑ k ∈ s, ‖c k - ctFourierCoeff T x k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  linarith

/-- Bessel's inequality over any finite set of harmonics. -/
theorem ctFourier_bessel_finset {T : ℝ} (hT : 0 < T) {x : CTSignal ℂ}
    (hx : IntervalIntegrable x volume 0 T)
    (hx2 : IntervalIntegrable (fun t => ‖x t‖ ^ 2) volume 0 T)
    (s : Finset ℤ) :
    ∑ k ∈ s, ‖ctFourierCoeff T x k‖ ^ 2 ≤ ctPeriodEnergy x T / T := by
  have hid := ctFourier_l2_error_identity hT hx hx2 s (ctFourierCoeff T x)
  have hnonneg :
      0 ≤ (1 / T) *
        ∫ t in (0 : ℝ)..T,
          ‖x t - ∑ k ∈ s, ctFourierCoeff T x k *
            ctTone ((k : ℝ) * ctFundamentalFreq T) t‖ ^ 2 := by
    refine mul_nonneg (one_div_nonneg.mpr hT.le) ?_
    exact intervalIntegral.integral_nonneg hT.le fun t _ => sq_nonneg _
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero] at hid
  rw [one_div] at hid hnonneg
  rw [div_eq_mul_inv, mul_comm (ctPeriodEnergy x T) T⁻¹]
  linarith

/-- Square-summability of Fourier coefficients (`ℓ²`) and Bessel's inequality
`∑' k, ‖a_k‖² ≤ E_T(x) / T`. -/
theorem ctFourier_bessel {T : ℝ} (hT : 0 < T) {x : CTSignal ℂ}
    (hx : IntervalIntegrable x volume 0 T)
    (hx2 : IntervalIntegrable (fun t => ‖x t‖ ^ 2) volume 0 T) :
    Summable (fun k : ℤ => ‖ctFourierCoeff T x k‖ ^ 2) ∧
      ∑' k : ℤ, ‖ctFourierCoeff T x k‖ ^ 2 ≤ ctPeriodEnergy x T / T := by
  have hbd : ∀ s : Finset ℤ, ∑ k ∈ s, ‖ctFourierCoeff T x k‖ ^ 2 ≤ ctPeriodEnergy x T / T :=
    ctFourier_bessel_finset hT hx hx2
  have hsum : Summable (fun k : ℤ => ‖ctFourierCoeff T x k‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hbd
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbd⟩

lemma ctFourierPartialSum_error_le {T : ℝ} {x : CTSignal ℂ} {a : ℤ → ℂ}
    (ha : Summable (fun k : ℤ => ‖a k‖)) (hx : HasCTFourierSeries T x a) (N : ℕ) (t : ℝ) :
    ‖x t - ctFourierPartialSum T a N t‖ ≤ ∑' k : ℤ, ‖a k‖ - ∑ k ∈ sites N, ‖a k‖ := by
  have hlim_M :
      Tendsto (fun M : ℕ => ‖ctFourierPartialSum T a M t - ctFourierPartialSum T a N t‖)
        atTop (𝓝 ‖x t - ctFourierPartialSum T a N t‖) :=
    ((hasCTFourierSeries_tendsto_partialSum hx t).sub_const _).norm
  have hlim_rhs :
      Tendsto (fun M : ℕ => ∑ k ∈ sites M, ‖a k‖ - ∑ k ∈ sites N, ‖a k‖)
        atTop (𝓝 (∑' k : ℤ, ‖a k‖ - ∑ k ∈ sites N, ‖a k‖)) :=
    (hasSum_tendsto_sites ha.hasSum).sub_const _
  refine le_of_tendsto_of_tendsto hlim_M hlim_rhs ?_
  filter_upwards [Filter.eventually_ge_atTop N] with M hNM
  have hsub : sites N ⊆ sites M := fun k hk => by
    simp only [sites, Finset.mem_Icc] at hk ⊢
    omega
  have hdiff_sum :
      ctFourierPartialSum T a M t - ctFourierPartialSum T a N t =
        ∑ k ∈ sites M \ sites N, a k * ctTone ((k : ℝ) * ctFundamentalFreq T) t := by
    simp only [ctFourierPartialSum]
    rw [← Finset.sum_sdiff hsub]
    ring
  have hdiff_norm :
      ∑ k ∈ sites M, ‖a k‖ - ∑ k ∈ sites N, ‖a k‖ = ∑ k ∈ sites M \ sites N, ‖a k‖ := by
    rw [← Finset.sum_sdiff hsub]
    ring
  rw [hdiff_sum, hdiff_norm]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, ctTone_norm, mul_one]

lemma tendstoUniformly_ctFourierPartialSum {T : ℝ} {x : CTSignal ℂ} {a : ℤ → ℂ}
    (ha : Summable (fun k : ℤ => ‖a k‖)) (hx : HasCTFourierSeries T x a) :
    TendstoUniformly (fun N => ctFourierPartialSum T a N) x atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have hdiff :
      Tendsto (fun N : ℕ => ∑' k : ℤ, ‖a k‖ - ∑ k ∈ sites N, ‖a k‖) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℤ, ‖a k‖)).sub (hasSum_tendsto_sites ha.hasSum)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hdiff) ε hε
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN t => ?_⟩
  have hNt := hN₀ N hN
  have hnonneg : 0 ≤ ∑' k : ℤ, ‖a k‖ - ∑ k ∈ sites N, ‖a k‖ :=
    sub_nonneg.mpr (ha.sum_le_tsum (sites N) fun _ _ => norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hNt
  rw [dist_eq_norm]
  exact (ctFourierPartialSum_error_le ha hx N t).trans_lt hNt

lemma continuous_of_hasCTFourierSeries {T : ℝ} {x : CTSignal ℂ} {a : ℤ → ℂ}
    (ha : Summable (fun k : ℤ => ‖a k‖)) (hx : HasCTFourierSeries T x a) :
    Continuous x := by
  have hunif := tendstoUniformly_ctFourierPartialSum ha hx
  have hcont : ∀ N : ℕ, Continuous (ctFourierPartialSum T a N) :=
    fun N => continuous_finset_sum_ctTone (sites N) a T
  exact hunif.continuous (Filter.Eventually.of_forall hcont).frequently

/-- Parseval's relation for absolutely convergent continuous-time Fourier series:
`(1/T) ∫₀ᵀ ‖x(t)‖² dt = ∑' k, ‖a_k‖²` (Oppenheim § 3.5). -/
theorem ctFourier_parseval_of_summable {T : ℝ} (hT : 0 < T) {x : CTSignal ℂ} {a : ℤ → ℂ}
    (ha : Summable (fun k : ℤ => ‖a k‖)) (hx : HasCTFourierSeries T x a) :
    ctPeriodEnergy x T / T = ∑' k : ℤ, ‖a k‖ ^ 2 := by
  have ha_sq : Summable (fun k : ℤ => ‖a k‖ ^ 2) := by
    refine Summable.of_norm_bounded (g := fun k => (∑' m : ℤ, ‖a m‖) * ‖a k‖) (ha.mul_left _) ?_
    intro k
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact ha.le_tsum k fun _ _ => norm_nonneg _
  have hx_cont : Continuous x := continuous_of_hasCTFourierSeries ha hx
  have hx_int : IntervalIntegrable x volume 0 T := hx_cont.intervalIntegrable 0 T
  have hx2_int : IntervalIntegrable (fun t => ‖x t‖ ^ 2) volume 0 T :=
    (hx_cont.norm.pow 2).intervalIntegrable 0 T
  have hcoeff : ∀ k : ℤ, ctFourierCoeff T x k = a k := ctFourierCoeff_of_summable hT ha hx
  have hle : ∑' k : ℤ, ‖a k‖ ^ 2 ≤ ctPeriodEnergy x T / T := by
    simpa only [hcoeff] using (ctFourier_bessel hT hx_int hx2_int).2
  have hge : ctPeriodEnergy x T / T ≤ ∑' k : ℤ, ‖a k‖ ^ 2 := by
    have htend_l2 :
        Tendsto
          (fun N : ℕ =>
            (1 / T) * ∫ t in (0 : ℝ)..T, ‖x t - ctFourierPartialSum T a N t‖ ^ 2)
          atTop (𝓝 0) := by
      have hdiff :
          Tendsto (fun N : ℕ => ∑' k : ℤ, ‖a k‖ - ∑ k ∈ sites N, ‖a k‖) atTop (𝓝 0) := by
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ∑' k : ℤ, ‖a k‖)).sub (hasSum_tendsto_sites ha.hasSum)
      have htail :
          Tendsto (fun N : ℕ => (∑' k : ℤ, ‖a k‖ - ∑ k ∈ sites N, ‖a k‖) ^ 2) atTop (𝓝 0) := by
        simpa using hdiff.pow 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail ?_ ?_
      · intro N
        refine mul_nonneg (one_div_nonneg.mpr hT.le) ?_
        exact intervalIntegral.integral_nonneg hT.le fun t _ => sq_nonneg _
      · intro N
        have hint_diff :
            IntervalIntegrable (fun t => ‖x t - ctFourierPartialSum T a N t‖ ^ 2) volume 0 T := by
          have hcont_N : Continuous (ctFourierPartialSum T a N) :=
            continuous_finset_sum_ctTone (sites N) a T
          exact ((hx_cont.sub hcont_N).norm.pow 2).intervalIntegrable 0 T
        have hint_mono :=
          intervalIntegral.integral_mono_on hT.le hint_diff intervalIntegrable_const
            fun t _ => pow_le_pow_left₀ (norm_nonneg _)
              (ctFourierPartialSum_error_le ha hx N t) 2
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_mono
        calc (1 / T) * ∫ t in (0 : ℝ)..T, ‖x t - ctFourierPartialSum T a N t‖ ^ 2
            ≤ (1 / T) * (T * (∑' k : ℤ, ‖a k‖ - ∑ k ∈ sites N, ‖a k‖) ^ 2) :=
              mul_le_mul_of_nonneg_left hint_mono (one_div_nonneg.mpr hT.le)
          _ = (∑' k : ℤ, ‖a k‖ - ∑ k ∈ sites N, ‖a k‖) ^ 2 := by field_simp [hT.ne']
    have htend_rhs :
        Tendsto (fun N : ℕ => ctPeriodEnergy x T / T - ∑ k ∈ sites N, ‖a k‖ ^ 2)
          atTop (𝓝 (ctPeriodEnergy x T / T - ∑' k : ℤ, ‖a k‖ ^ 2)) :=
      tendsto_const_nhds.sub (hasSum_tendsto_sites ha_sq.hasSum)
    have hfun_eq :
        (fun N : ℕ => (1 / T) * ∫ t in (0 : ℝ)..T, ‖x t - ctFourierPartialSum T a N t‖ ^ 2) =
          fun N : ℕ => ctPeriodEnergy x T / T - ∑ k ∈ sites N, ‖a k‖ ^ 2 := by
      ext N
      have hid := ctFourier_l2_error_identity hT hx_int hx2_int (sites N) a
      simp only [hcoeff, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero, add_zero] at hid
      simpa [ctFourierPartialSum, div_eq_mul_inv, mul_comm] using hid
    rw [hfun_eq] at htend_l2
    have hzero := tendsto_nhds_unique htend_rhs htend_l2
    linarith
  exact le_antisymm hge hle

/-- Combined average-power Parseval theorem for periodic continuous-time signals
with absolutely summable Fourier coefficients. -/
theorem ctPower_of_ctFourier {T : ℝ} (hT : 0 < T) {x : CTSignal ℂ} {a : ℤ → ℂ}
    (hx_per : Function.Periodic x T) (ha : Summable (fun k : ℤ => ‖a k‖))
    (hx : HasCTFourierSeries T x a) :
    HasCTPower x (∑' k : ℤ, ‖a k‖ ^ 2) := by
  have hx_cont := continuous_of_hasCTFourierSeries ha hx
  have hpow := ctPower_of_periodic hx_per hT ((hx_cont.norm.pow 2).intervalIntegrable 0 T)
  rwa [ctFourier_parseval_of_summable hT ha hx] at hpow

/-- Worked Example (Oppenheim Example 3.2): Fourier coefficients of a single
harmonic `ctTone (m * (2π / T))` are `δ_{m,k}`. -/
@[simp]
theorem ctFourierCoeff_harmonic {T : ℝ} (hT : 0 < T) (m k : ℤ) :
    ctFourierCoeff T (ctTone ((m : ℝ) * ctFundamentalFreq T)) k =
      if m = k then 1 else 0 := by
  simpa [ctFourierCoeff] using ctTone_orthogonality hT m k

/-- Worked Example (Oppenheim Example 3.2): Fourier coefficients of the cosine
`t ↦ cos(2π t / T)` are `1/2` at `k = ±1` and `0` elsewhere. -/
theorem ctFourierCoeff_cosine {T : ℝ} (hT : 0 < T) (k : ℤ) :
    ctFourierCoeff T (fun t => ((Real.cos (ctFundamentalFreq T * t) : ℝ) : ℂ)) k =
      if k = 1 ∨ k = -1 then (1 / 2 : ℂ) else 0 := by
  have hcos :
      (fun t => ((Real.cos (ctFundamentalFreq T * t) : ℝ) : ℂ)) =
        fun t => ∑ m ∈ ({1, -1} : Finset ℤ),
          (1 / 2 : ℂ) * ctTone ((m : ℝ) * ctFundamentalFreq T) t := by
    ext t
    rw [Finset.sum_pair (by decide)]
    have hre : ((Real.cos (ctFundamentalFreq T * t) : ℝ) : ℂ) =
        Complex.cos (ctFundamentalFreq T * t) := by
      simp
    rw [hre, Complex.cos]
    simp only [ctTone]
    push_cast
    ring_nf
  rw [hcos, ctFourierCoeff_finset_sum hT ({1, -1} : Finset ℤ) (fun _ => (1 / 2 : ℂ)) k]
  simp [Finset.mem_insert, Finset.mem_singleton]

lemma ctWrapHalf_periodic {T : ℝ} (hT : T ≠ 0) :
    Function.Periodic (ctWrapHalf T) T := by
  intro t
  unfold ctWrapHalf
  have hdiv : (t + T + T / 2) / T = (t + T / 2) / T + 1 := by
    field_simp [hT]
    ring
  rw [hdiv, Int.floor_add_one]
  push_cast
  ring

lemma ctWrapHalf_eq_self {T t : ℝ} (hT : 0 < T) (ht₁ : -T / 2 ≤ t) (ht₂ : t < T / 2) :
    ctWrapHalf T t = t := by
  unfold ctWrapHalf
  have h0 : 0 ≤ (t + T / 2) / T := div_nonneg (by linarith) hT.le
  have h1 : (t + T / 2) / T < 1 := (div_lt_one hT).mpr (by linarith)
  have hfl : ⌊(t + T / 2) / T⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
  simp [hfl]

/-- Periodicity of `ctSquareWave T T₁`. -/
theorem ctSquareWave_periodic {T : ℝ} (hT : T ≠ 0) (T₁ : ℝ) :
    Function.Periodic (ctSquareWave T T₁) T := by
  intro t
  dsimp only [ctSquareWave]
  rw [ctWrapHalf_periodic hT t]

/-- Worked Example (Oppenheim Example 3.5): Fourier coefficients of the
`T`-periodic square wave `ctSquareWave T T₁` for `0 < T₁ < T / 2`. -/
theorem ctFourierCoeff_squareWave {T T₁ : ℝ} (hT : 0 < T) (hT₁ : 0 < T₁)
    (hsub : T₁ < T / 2) (k : ℤ) :
    ctFourierCoeff T (ctSquareWave T T₁) k =
      if k = 0 then ((2 * T₁ / T : ℝ) : ℂ)
      else Complex.sin ((k : ℝ) * ctFundamentalFreq T * T₁) / ((k : ℂ) * Real.pi) := by
  rw [ctFourierCoeff_eq_integral_centered hT.ne' (ctSquareWave_periodic hT.ne' T₁) k]
  let g : ℝ → ℂ := fun t => if |t| < T₁ then star (ctTone ((k : ℝ) * ctFundamentalFreq T) t) else 0
  have hint_eq :
      (∫ t in (-T / 2)..(T / 2),
          ctSquareWave T T₁ t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
        ∫ t in (-T / 2)..(T / 2), g t := by
    refine intervalIntegral.integral_congr_uIoo ?_
    intro t ht
    rw [Set.uIoo_of_le (by linarith : -T / 2 ≤ T / 2)] at ht
    have hwrap := ctWrapHalf_eq_self hT ht.1.le ht.2
    dsimp only [ctSquareWave, g]
    rw [hwrap]
    split_ifs <;> simp
  rw [hint_eq]
  have hcont : Continuous (fun t => star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) :=
    continuous_star_ctTone _
  have hint_all : IntervalIntegrable g volume (-T / 2) (T / 2) := by
    have hm : Measurable g :=
      Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
        hcont.measurable measurable_const
    refine IntervalIntegrable.mono_fun
      ((hcont.norm.intervalIntegrable (-T / 2) (T / 2))) hm.aestronglyMeasurable ?_
    refine ae_of_all _ fun t => ?_
    dsimp only [g]
    split_ifs <;> simp
  have h_l : ∫ t in (-T / 2)..(-T₁), g t = 0 := by
    have hcongr : ∫ t in (-T / 2)..(-T₁), g t = ∫ _ in (-T / 2)..(-T₁), (0 : ℂ) := by
      refine intervalIntegral.integral_congr_uIoo ?_
      intro t ht
      rw [Set.uIoo_of_le (by linarith)] at ht
      have habs : T₁ < |t| := lt_abs.mpr (Or.inr (by linarith [ht.2]))
      simp [g, not_lt.mpr habs.le]
    simpa using hcongr
  have h_r : ∫ t in T₁..(T / 2), g t = 0 := by
    have hcongr : ∫ t in T₁..(T / 2), g t = ∫ _ in T₁..(T / 2), (0 : ℂ) := by
      refine intervalIntegral.integral_congr_uIoo ?_
      intro t ht
      rw [Set.uIoo_of_le (by linarith)] at ht
      have habs : T₁ < |t| := lt_abs.mpr (Or.inl ht.1)
      simp [g, not_lt.mpr habs.le]
    simpa using hcongr
  have h_mid : ∫ t in (-T₁)..T₁, g t = ∫ t in (-T₁)..T₁,
      star (ctTone ((k : ℝ) * ctFundamentalFreq T) t) := by
    refine intervalIntegral.integral_congr_uIoo ?_
    intro t ht
    rw [Set.uIoo_of_le (by linarith)] at ht
    have habs : |t| < T₁ := abs_lt.mpr ht
    simp [g, habs]
  have ha1 : IntervalIntegrable g volume (-T / 2) (-T₁) :=
    hint_all.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have ha2 : IntervalIntegrable g volume (-T₁) (T / 2) :=
    hint_all.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, le_rfl⟩)))
  have ha3 : IntervalIntegrable g volume (-T₁) T₁ :=
    hint_all.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have ha4 : IntervalIntegrable g volume T₁ (T / 2) :=
    hint_all.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, le_rfl⟩)))
  have hsplit1 :
      ∫ t in (-T / 2)..(T / 2), g t =
        ∫ t in (-T₁)..T₁, star (ctTone ((k : ℝ) * ctFundamentalFreq T) t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals ha1 ha2,
      ← intervalIntegral.integral_add_adjacent_intervals ha3 ha4, h_l, h_r, h_mid]
    ring
  rw [hsplit1]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, ctTone, Complex.ofReal_zero, Complex.exp_zero,
      star_one, intervalIntegral.integral_const, sub_neg_eq_add, ↓reduceIte]
    rw [Complex.real_smul]
    push_cast
    field_simp [hT.ne']
    ring
  · simp only [hk, ↓reduceIte]
    set ω : ℂ := -(((k : ℝ) * ctFundamentalFreq T : ℝ) * Complex.I)
    have hω : ω ≠ 0 := by
      have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hf : ctFundamentalFreq T ≠ 0 := by simp [ctFundamentalFreq, Real.pi_ne_zero, hT.ne']
      exact neg_ne_zero.mpr
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hkR hf)) Complex.I_ne_zero)
    have heq : (fun t : ℝ => star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
        fun t : ℝ => Complex.exp (ω * (t : ℂ)) := by
      ext t
      rw [conj_ctTone]
      simp only [ctTone, ω]
      congr 1
      push_cast
      ring
    rw [heq, integral_exp_mul_complex hω]
    have hsin :
        ((1 / T : ℝ) : ℂ) *
          ((Complex.exp (ω * (T₁ : ℂ)) - Complex.exp (ω * ((-T₁ : ℝ) : ℂ))) / ω) =
        Complex.sin ((k : ℝ) * ctFundamentalFreq T * T₁) / ((k : ℂ) * Real.pi) := by
      rw [Complex.sin]
      have h1 : ω * (T₁ : ℂ) = -(((k : ℝ) * ctFundamentalFreq T * T₁ : ℝ) * Complex.I) := by
        simp only [ω]
        push_cast
        ring
      have h2 : ω * ((-T₁ : ℝ) : ℂ) =
          (((k : ℝ) * ctFundamentalFreq T * T₁ : ℝ) * Complex.I) := by
        simp only [ω, Complex.ofReal_neg]
        push_cast
        ring
      have harg :
          Complex.exp (ω * (T₁ : ℂ)) - Complex.exp (ω * ((-T₁ : ℝ) : ℂ)) =
            -(Complex.exp (((k : ℝ) * ctFundamentalFreq T * T₁ : ℝ) * Complex.I) -
              Complex.exp (-(((k : ℝ) * ctFundamentalFreq T * T₁ : ℝ) * Complex.I))) := by
        rw [h1, h2]
        ring
      rw [harg]
      simp only [ω, ctFundamentalFreq]
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hpi, hkC, hTC, hI]
      rw [Complex.I_sq]
      ring
    exact hsin

end SignalProcessingLib
