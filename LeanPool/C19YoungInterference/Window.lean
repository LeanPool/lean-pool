/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Refinement
public import LeanPool.C19YoungInterference.RetardedTrace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Time-window measurement from one local sequence of samples -/

@[expose] public section

namespace YoungInterference.Window

noncomputable section
open MeasureTheory
open scoped BigOperators Topology Interval
open Screen Native Amplitude Refinement Filter

/-- Coordinate time at the given native layer. -/
def time (step : ℝ) (n : ℕ) : ℝ := n * step

/-- Exact phasor integral across one detector time panel. -/
def phaseWeight (omega step : ℝ) (n : ℕ) : ℂ :=
  ∫ t in time step n..time step (n + 1), phasor (omega * t)

private theorem phasor_norm (t : ℝ) : ‖phasor t‖ = 1 := by
  have hs := normSq_phasor t
  rw [Complex.normSq_eq_norm_sq] at hs
  nlinarith [norm_nonneg (phasor t)]

private theorem phasor_continuity : Continuous phasor := by
  have he : phasor = fun t => (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    funext t
    apply Complex.ext <;> simp only [phasor, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_zero]
  rw [he]
  fun_prop

private theorem time_diff (step : ℝ) (n : ℕ) : time step (n + 1) - time step n = step := by
  simp [time, add_mul]

theorem weight_bound (omega step : ℝ) (hs : 0 ≤ step) (n : ℕ) :
    ‖phaseWeight omega step n‖ ≤ step := by
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => phasor (omega * t)) (a := time step n) (b := time step (n + 1))
    (C := 1) (fun t _ => (phasor_norm _).le)
  simpa [phaseWeight, time_diff, abs_of_nonneg hs] using ht

/-- Time-panel demodulation with the signal sampled at each panel start. -/
def quadrature (omega step : ℝ) (count : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ j : Fin count, phaseWeight omega step j.val * f (time step j.val)

theorem quadrature_error (omega step L : ℝ) (hs : 0 ≤ step) (count : ℕ)
    (f : ℝ → ℂ) (hf : Continuous f) (hlip : ∀ t u, ‖f t - f u‖ ≤ L * |t - u|) (hL : 0 ≤ L) :
    ‖quadrature omega step count f -
      (∫ t in 0..time step count, toneIntegrand omega f t)‖ ≤ (count : ℝ) * step * (L * step) := by
  have hcont : Continuous (toneIntegrand omega f) := by
    unfold toneIntegrand
    exact (phasor_continuity.comp (continuous_const.mul continuous_id)).mul hf
  have hsum : ∫ t in (0 : ℝ)..time step count, toneIntegrand omega f t =
      ∑ j : Fin count, ∫ t in time step j.val..time step (j.val + 1), toneIntegrand omega f t := by
    have he := (intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := time step)
      (fun k (_ : k < count) => hcont.intervalIntegrable _ _)).symm
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      ∫ t in time step k..time step (k + 1), toneIntegrand omega f t) count]
    simpa only [time, Nat.cast_zero, zero_mul] using he
  rw [hsum, quadrature, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm (j : Fin count) :
      ‖phaseWeight omega step j.val * f (time step j.val) -
        ∫ t in time step j.val..time step (j.val + 1), toneIntegrand omega f t‖ ≤
        (L * step) * step := by
    have h₀ : Continuous (fun t => phasor (omega * t) * f (time step j.val)) :=
      (phasor_continuity.comp (continuous_const.mul continuous_id)).mul continuous_const
    unfold phaseWeight
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub
      (h₀.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hdiff : time step j.val ≤ time step (j.val + 1) := by
      linarith [time_diff step j.val]
    have hp := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := L * step) (a := time step j.val) (b := time step (j.val + 1))
      (f := fun t => phasor (omega * t) * f (time step j.val) - toneIntegrand omega f t)
      (fun t ht => by
        rw [Set.uIoc_of_le hdiff] at ht
        rw [toneIntegrand, ← mul_sub, norm_mul, phasor_norm, one_mul]
        have hj : |time step j.val - t| ≤ step := by
          rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le)]
          linarith [ht.2,time_diff step j.val]
        exact (hlip _ _).trans (mul_le_mul_of_nonneg_left hj hL))
    simpa only [time_diff, abs_of_nonneg hs] using hp
  calc
    _ ≤ ∑ _ : Fin count, (L * step) * step := Finset.sum_le_sum (fun j _ => hterm j)
    _ = _ := by simp; ring

/-- All samples sit at one detector position. The phase comes from a single
time reference and the weights integrate it on the successive panels. -/
def detector (N count : ℕ) (x : Torus N) (omega step : ℝ) : LocalDetector N (Fin count) where
  site := fun _ => x
  time := Fin.val
  weight := fun j => phaseWeight omega step j.val

theorem detector_weight (N count : ℕ) (x : Torus N) (omega step : ℝ) (hs : 0 ≤ step) :
    (detector N count x omega step).recordWeight ≤ (count : ℝ) * step := by
  calc
    _ ≤ ∑ _ : Fin count, step := Finset.sum_le_sum (fun j _ => weight_bound omega step hs j.val)
    _ = _ := by simp

theorem reference_record (N count : ℕ) (x : Torus N) (omega step : ℝ)
    (u : ℕ → Scalar N) (f : ℝ → ℂ)
    (hf : ∀ j : Fin count, (u j.val x : ℂ) = f (time step j.val)) :
    (detector N count x omega step).record u = quadrature omega step count f := by
  unfold LocalDetector.record quadrature detector
  exact Finset.sum_congr rfl (fun j _ => by rw [hf j])

/-- Uniform field error and ordinary time-sampling error both enter the
same physical detector signal, before taking intensity. -/
theorem window_error (N count : ℕ) (x : Torus N) (omega step L E : ℝ)
    (hs : 0 ≤ step) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (u v : ℕ → Scalar N) (f : ℝ → ℂ) (hf : Continuous f)
    (hlip : ∀ t s, ‖f t - f s‖ ≤ L * |t - s|)
    (href : ∀ j : Fin count, (v j.val x : ℂ) = f (time step j.val))
    (hu : ∀ j : Fin count, |u j.val x - v j.val x| ≤ E) :
    ‖(detector N count x omega step).record u -
      (∫ t in 0..time step count, toneIntegrand omega f t)‖ ≤
        (count : ℝ) * step * (E + L * step) := by
  let D := detector N count x omega step
  have h₁ := D.record_error u v E hu
  have h₂ := quadrature_error omega step L hs count f hf hlip hL
  have ht : D.record v = quadrature omega step count f :=
    reference_record N count x omega step v f href
  change ‖D.record u - _‖ ≤ _
  calc
    _ ≤ ‖D.record u - D.record v‖ +
        ‖D.record v - ∫ t in 0..time step count, toneIntegrand omega f t‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((count : ℝ) * step) * E + (count : ℝ) * step * (L * step) :=
      add_le_add (h₁.trans (mul_le_mul_of_nonneg_right
        (detector_weight N count x omega step hs) hE)) (by simpa only [ht] using h₂)
    _ = _ := by ring



end
end YoungInterference.Window
