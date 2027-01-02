/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Books.Oppenheim.Examples03
public import LeanPool.SignalProcessingLib.Signals.CTFourierProperties
public import LeanPool.SignalProcessingLib.Signals.DTFourierSeries
public import LeanPool.SignalProcessingLib.Systems.FrequencyResponse

/-!
# Signals and Systems, Chapter 3

A companion to A. V. Oppenheim, A. S. Willsky and S. H. Nawab, second edition.
Reusable definitions and theorems live in the topic modules. This file and
`Examples03` connect them across Sections 3.1 through 3.10.

* 3.1–3.5 Continuous-time Fourier series — `ctFourierCoeff`,
  `ctTone_orthogonality`, `ctFourierCoeff_of_summable`, `ctFourier_best_approx`,
  `ctFourier_bessel`, `ctFourier_parseval_of_summable`, `ctFourierCoeff_deriv`,
  and `ctFourierCoeff_periodicConv`.
* 3.6–3.7 Discrete-time Fourier series — `dtFourierCoeff`, `dtFourierSynth`,
  `dtFourierSynth_dtFourierCoeff`, `dtFourierCoeff_dtFourierSynth`,
  `dtFourierCoeff_periodicConv`, `dtFourierCoeff_mul`, and `dtFourier_parseval`.
* 3.8–3.10 Filtering periodic signals and frequency response — `ctFreqResponse`,
  `dtFreqResponse`, `hasCTConv_ctTone`, `hasDTConv_dtTone`,
  `hasDTConv_periodic_fourier`, `hasCTConv_periodic_fourier`,
  `ctFreqResponse_rcLowpass`, and `dtFreqResponse_firstOrder`.
-/

@[expose] public section

namespace SignalProcessingLib.Books.Oppenheim.Chapter03

/-- Continuous-time periodic Fourier series analysis, Bessel inequality, and
Parseval average power under absolute summability. -/
theorem ct_fourier_synthesis_summary {T : ℝ} (hT : 0 < T) {x : CTSignal ℂ} {a : ℤ → ℂ}
    (hx_per : Function.Periodic x T) (ha : Summable (fun k => ‖a k‖))
    (hx : HasCTFourierSeries T x a) :
    (∀ k, ctFourierCoeff T x k = a k) ∧
      ctPeriodEnergy x T / T = ∑' k : ℤ, ‖a k‖ ^ 2 ∧
      HasCTPower x (∑' k : ℤ, ‖a k‖ ^ 2) :=
  ⟨ctFourierCoeff_of_summable hT ha hx, ctFourier_parseval_of_summable hT ha hx,
    ctPower_of_ctFourier hT hx_per ha hx⟩

/-- Discrete-time periodic Fourier series exact inversion, convolution–product
duality, and exact Parseval average power. -/
theorem dt_fourier_duality_summary {N : ℕ} (hN : 0 < N) {x y : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) (hy : Function.Periodic y (N : ℤ)) :
    (∀ n, dtFourierSynth N (dtFourierCoeff N x) n = x n) ∧
      (∀ k, dtFourierCoeff N (dtPeriodicConv N x y) k =
        (N : ℂ) * dtFourierCoeff N x k * dtFourierCoeff N y k) ∧
      HasDTPower x (∑ k ∈ Finset.range N, ‖dtFourierCoeff N x k‖ ^ 2) :=
  ⟨dtFourierSynth_dtFourierCoeff hN hx, dtFourierCoeff_periodicConv hN hy,
    dtPower_of_dtFourierCoeff hN hx⟩

/-- Frequency-response eigenfunctions and periodic-filtering output average
power in discrete time. -/
theorem dt_periodic_filtering_summary {N : ℕ} (hN : 0 < N) {x h : DTSignal ℂ}
    (hx : Function.Periodic x (N : ℤ)) (hh : Summable (fun k => ‖h k‖)) :
    (∀ Ω, HasDTConv (dtTone Ω) h (fun n => dtFreqResponse h Ω * dtTone Ω n)) ∧
      (∀ k, dtFourierCoeff N (dtConv x h) k =
        dtFreqResponse h ((k : ℝ) * dtFundamentalFreq N) * dtFourierCoeff N x k) ∧
      HasDTPower (dtConv x h)
        (∑ k ∈ Finset.range N,
          ‖dtFreqResponse h ((k : ℝ) * dtFundamentalFreq N)‖ ^ 2 *
            ‖dtFourierCoeff N x k‖ ^ 2) :=
  ⟨hasDTConv_dtTone hh, dtFourierCoeff_dtConv_periodic hN hx hh,
    dtPower_dtConv_periodic hN hx hh⟩

end SignalProcessingLib.Books.Oppenheim.Chapter03
