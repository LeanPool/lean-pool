/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.CTFourierProperties
public import LeanPool.SignalProcessingLib.Signals.DTFourierSeries
public import LeanPool.SignalProcessingLib.Systems.FrequencyResponse

/-!
# Chapter 3 applications

Selected worked applications and structural contrasts from Chapter 3 of
Oppenheim, Willsky and Nawab, second edition.
-/

@[expose] public section

namespace SignalProcessingLib.Books.Oppenheim.Chapter03

/-- Real even periodic continuous-time waveforms have purely real and even
Fourier series coefficients. -/
theorem real_even_ct_coefficients {T : ℝ} (hT : T ≠ 0) {x : CTSignal ℂ}
    (hx : Function.Periodic x T) (hreal : ∀ t, star (x t) = x t)
    (heven : Function.Even x) (k : ℤ) :
    ctFourierCoeff T x (-k) = ctFourierCoeff T x k ∧
      (ctFourierCoeff T x k).im = 0 :=
  ⟨ctFourierCoeff_even hT hx heven k, ctFourierCoeff_real_even_im hT hx hreal heven k⟩

/-- Filtering a cosine `t ↦ cos(2π t / T)` through the first-order RC lowpass
filter `h(t) = a e^{-at} u(t)` scales its `k = ±1` Fourier coefficients by
`a / (a ± j ω₀)`. -/
theorem cosine_through_rcLowpass {T a : ℝ} (_hT : 0 < T) (ha : 0 < a) :
    let h : CTSignal ℂ := fun t => ((a * rightExponential a t : ℝ) : ℂ)
    ctFreqResponse h (ctFundamentalFreq T) =
      (a : ℂ) / ((a : ℂ) + (ctFundamentalFreq T : ℂ) * Complex.I) ∧
      ctFreqResponse h (-ctFundamentalFreq T) =
        star (ctFreqResponse h (ctFundamentalFreq T)) := by
  intro h
  refine ⟨ctFreqResponse_rcLowpass ha (ctFundamentalFreq T), ?_⟩
  exact ctFreqResponse_neg_of_real (fun τ => by simp [h]) (ctFundamentalFreq T)

/-- Shifting a discrete-time periodic signal multiplies its DTFS coefficients
by unit-modulus complex exponentials and therefore preserves its average power. -/
theorem dt_shift_preserves_fourier_power {N : ℕ} (hN : 0 < N) {x : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) (n₀ : ℤ) :
    HasDTPower (shift n₀ x) (∑ k ∈ Finset.range N, ‖dtFourierCoeff N x k‖ ^ 2) := by
  have hx_shift : Function.Periodic (shift n₀ x) (N : ℤ) := fun n => by
    simp only [shift]
    have hsub : n + (N : ℤ) - n₀ = n - n₀ + (N : ℤ) := by ring
    rw [hsub, hx (n - n₀)]
  have hpow := dtPower_of_dtFourierCoeff hN hx_shift
  have hsum :
      (∑ k ∈ Finset.range N, ‖dtFourierCoeff N (shift n₀ x) k‖ ^ 2) =
        ∑ k ∈ Finset.range N, ‖dtFourierCoeff N x k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dtFourierCoeff_shift hN hx n₀ (k : ℤ), norm_mul, dtTone_norm, one_mul]
  rwa [hsum] at hpow

/-- Frequency response of a cascade of a causal first-order recursive filter and
a first-difference highpass filter multiplies their frequency responses. -/
theorem cascade_firstOrder_firstDiff {r : ℝ} (hr : |r| < 1) (Ω : ℝ) :
    let h₁ : DTSignal ℂ := fun n => (rightGeometric r n : ℂ)
    let h₂ : DTSignal ℂ := dtFirstDiffImpulse
    dtFreqResponse (dtConv h₁ h₂) Ω =
      (1 - dtTone (-Ω) 1) / (1 - (r : ℂ) * dtTone (-Ω) 1) := by
  intro h₁ h₂
  have hh₁ : Summable (fun k : ℤ => ‖h₁ k‖) := by
    have hs := (summable_rightGeometric_iff r).mpr hr
    simpa [h₁] using hs
  have hh₂ : Summable (fun k : ℤ => ‖h₂ k‖) := by
    let s : Finset ℤ := {0, 1}
    refine summable_of_ne_finset_zero (s := s) fun k hk => ?_
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk.2
    simp [h₂, dtFirstDiffImpulse, dtImpulse, hk.1, hk1]
  rw [dtFreqResponse_dtConv hh₁ hh₂ Ω, dtFreqResponse_firstOrder hr Ω,
    dtFreqResponse_firstDiff Ω]
  ring

end SignalProcessingLib.Books.Oppenheim.Chapter03
