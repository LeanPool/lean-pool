/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralEarlyFinite
public import LeanPool.C149.C149.DRE43ThresholdSupport
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith

/-! Interval bounds for the positive-threshold part of the finite early profile. -/

@[expose] public section


noncomputable section
open MeasureTheory Set Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.GeneralEarlyIntegral

/-- The threshold averaging step of Proposition43.4. These are the literal
bounded rate integrals, with no optimization or minimax interchange. The
following spectral wrapper will discharge the pointwise and nesting inputs. -/
theorem nested_positive_threshold_integral
    (alpha beta a lambda K : ℝ) (halpha : 0 < alpha) (hbeta : alpha < beta)
    (g k l : ℝ → ℝ)
    (hg : ∀ u v, IntervalIntegrable g volume u v)
    (hk : ∀ u v, IntervalIntegrable k volume u v)
    (hl : ∀ u v, IntervalIntegrable l volume u v)
    (hpoint : ∀ s ∈ Ioo 0 alpha,
      alpha * (g s - lambda * (k s + l s)) + (beta - alpha) * max 0 (a - lambda) * k s ≤ K)
    (hkpos : ∀ t, 0 ≤ k t)
    (hlate : ∀ t ∈ Ioo alpha beta, l t = 0 ∧ g t = a * k t)
    (hnested : ∀ s ∈ Ioo 0 alpha, ∀ t ∈ Ioo alpha beta, k t ≤ k s) :
    (∫ t in 0..beta, g t) - lambda * (∫ t in 0..beta, k t + l t) ≤ K := by
  let f : ℝ → ℝ := fun t => g t - lambda * (k t + l t)
  have hf : ∀ u v, IntervalIntegrable f volume u v := by
    intro u v
    exact (hg u v).sub (((hk u v).add (hl u v)).const_mul lambda)
  have hL (s : ℝ) (hs : s ∈ Ioo 0 alpha) :
      (∫ t in alpha..beta, k t) ≤ (beta - alpha) * k s := by
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo hbeta.le
      (hk alpha beta)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => k s) volume alpha beta)
      (fun t ht => hnested s hs t ht)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh
  have hNest := intervalIntegral.integral_mono_on_of_le_Ioo halpha.le
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => ∫ t in alpha..beta, k t) volume 0 alpha)
    ((hk 0 alpha).const_mul (beta - alpha)) hL
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    smul_eq_mul, sub_zero] at hNest
  have hPoint := intervalIntegral.integral_mono_on_of_le_Ioo halpha.le
    (((hf 0 alpha).const_mul alpha).add
      ((hk 0 alpha).const_mul ((beta - alpha) * max 0 (a - lambda))))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => K) volume 0 alpha)
    hpoint
  rw [intervalIntegral.integral_add ((hf 0 alpha).const_mul alpha)
    ((hk 0 alpha).const_mul ((beta - alpha) * max 0 (a - lambda))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hPoint
  simp only [smul_eq_mul, sub_zero] at hPoint
  have hLate : (∫ t in alpha..beta, f t) ≤
      max 0 (a - lambda) * (∫ t in alpha..beta, k t) := by
    calc
      _ ≤ ∫ t in alpha..beta, max 0 (a - lambda) * k t := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hbeta.le (hf alpha beta)
          ((hk alpha beta).const_mul _)
        intro t ht
        obtain ⟨hl0,hg0⟩ := hlate t ht
        simp only [f,hl0,hg0,add_zero]
        have hh := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (a - lambda)) (hkpos t)
        nlinarith
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hSplit := intervalIntegral.integral_add_adjacent_intervals (hf 0 alpha) (hf alpha beta)
  have hWhole : (∫ t in 0..beta, g t) - lambda * (∫ t in 0..beta, k t + l t) =
      ∫ t in 0..beta, f t := by
    dsimp only [f]
    rw [intervalIntegral.integral_sub (hg 0 beta)
      (((hk 0 beta).add (hl 0 beta)).const_mul lambda),
      intervalIntegral.integral_const_mul]
  rw [hWhole, ← hSplit]
  have hh := mul_le_mul_of_nonneg_left hNest (le_max_left (0:ℝ) (a - lambda))
  nlinarith

end C149.GeneralEarlyIntegral
