/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PassBMehler
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Tactic

/-! Differential and endpoint identities for the exact Pass B response time weight. -/

@[expose] public section

namespace C187.PassB.ResponseTimeWeight

open Mehler
open Filter Set MeasureTheory
open scoped Topology

noncomputable section

/-- The manuscript weight, with the initial value `a = δ`. -/
def weight (ω a : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-a * t) * scale ω t ^ k

theorem weight_zero_time (ω a : ℝ) (k : ℕ) :
    weight ω a k 0 = if k = 0 then 1 else 0 := by
  cases k <;> simp [weight, scale]

private theorem weight_smooth (ω a : ℝ) (k : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (weight ω a k) := by
  unfold weight scale
  fun_prop

theorem weight_hasDerivAt_zero_power (ω a t : ℝ) :
    HasDerivAt (weight ω a 0) (-a * weight ω a 0 t) t := by
  rw [show weight ω a 0 = drift a from funext (fun t => by simp [weight, drift])]
  exact drift_hasDerivAt a t

theorem weight_hasDerivAt_succ {ω : ℝ} (hω : ω ≠ 0) (a t : ℝ) (k : ℕ) :
    HasDerivAt (weight ω a (k + 1))
      (-a * weight ω a (k + 1) t + ((k + 1 : ℕ) : ℝ) * weight ω (a + 2 * ω) k t) t := by
  have h := (drift_hasDerivAt a t).mul ((scale_hasDerivAt hω t).pow (k + 1))
  convert h using 1
  · rfl
  · have hExp : Real.exp (-(a + 2 * ω) * t) = Real.exp (-a * t) * Real.exp (-ω * t) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      norm_cast
      ring
    simp only [weight, drift, Pi.pow_apply, Nat.add_sub_cancel]
    rw [hExp]
    ring

/-- One time derivative lowers the remaining scale power and shifts the damping. -/
theorem shiftedDerivative_weight_succ {ω : ℝ} (hω : ω ≠ 0) (a : ℝ) (k : ℕ) :
    (fun t => deriv (weight ω a (k + 1)) t + a * weight ω a (k + 1) t) =
      fun t => ((k + 1 : ℕ) : ℝ) * weight ω (a + 2 * ω) k t := by
  funext t
  rw [(weight_hasDerivAt_succ hω a t k).deriv]
  ring

/-- The factors `∂ₜ + a + 2*j*ω` are applied in increasing order of `j`. -/
def timeFactors (ω a : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f => timeFactors ω (a + 2 * ω) n (fun t => deriv f t + a * f t)

private theorem timeFactors_const_mul (ω a C : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    timeFactors ω a n (fun t => C * f t) = fun t => C * timeFactors ω a n f t := by
  induction n generalizing a f with
  | zero => rfl
  | succ n ih =>
    rw [timeFactors, timeFactors]
    have h : (fun t => deriv (fun s => C * f s) t + a * (C * f t)) =
        fun t => C * (deriv f t + a * f t) := by
      funext x
      rw [deriv_const_mul_field]
      ring
    rw [h, ih]

theorem timeFactors_weight_zero {ω : ℝ} (hω : ω ≠ 0) (a : ℝ) (k : ℕ) :
    timeFactors ω a (k + 1) (weight ω a k) = 0 := by
  induction k generalizing a with
  | zero =>
    funext t
    simp only [timeFactors, Pi.zero_apply, (weight_hasDerivAt_zero_power ω a t).deriv]
    ring
  | succ k ih =>
    rw [timeFactors, shiftedDerivative_weight_succ hω, timeFactors_const_mul, ih]
    funext t
    simp

/-- Boundary contribution at zero time. Derivatives below order `k` vanish. -/
theorem weight_boundary_jet {ω : ℝ} (hω : ω ≠ 0) (a : ℝ) {j k : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (weight ω a k) 0 = if j = k then (k.factorial : ℝ) else 0 := by
  induction j generalizing a k with
  | zero =>
    rw [iteratedDeriv_zero, weight_zero_time]
    cases k <;> simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hjk : j ≤ k := Nat.le_of_succ_le_succ hj
      have hd : deriv (weight ω a (k + 1)) =
          fun t => -a * weight ω a (k + 1) t +
            ((k + 1 : ℕ) : ℝ) * weight ω (a + 2 * ω) k t :=
        funext (fun t => (weight_hasDerivAt_succ hω a t k).deriv)
      rw [iteratedDeriv_succ', hd, iteratedDeriv_fun_add, iteratedDeriv_const_mul_field,
        iteratedDeriv_const_mul_field, ih a (by omega), ih (a + 2 * ω) hjk]
      · have hne : j ≠ k + 1 := by omega
        by_cases he : j = k
        · simp [he, Nat.factorial_succ]
        · simp [he, hne]
      · exact (contDiff_const.mul (weight_smooth ω a (k + 1))).contDiffAt
      · exact (contDiff_const.mul (weight_smooth ω (a + 2 * ω) k)).contDiffAt

/-- The scalar orbit paired with the exact response weight. -/
def weightedResponse (ω a : ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, weight ω a k t * f t

private theorem weight_hasDerivAt {ω : ℝ} (hω : ω ≠ 0) (a t : ℝ) (k : ℕ) :
    HasDerivAt (weight ω a k)
      (-a * weight ω a k t + (k : ℝ) * weight ω (a + 2 * ω) (k - 1) t) t := by
  cases k with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using
      weight_hasDerivAt_zero_power ω a t
  | succ k => exact weight_hasDerivAt_succ hω a t k

/-- Exact one-factor integration by parts on `(0, ∞)` for a scalar orbit.
The next weight has one less scale power and damping shifted by `2 * ω`.
For `k = 0` the next weight vanishes and the boundary is the orbit's value at zero.
The integration and boundary assumptions are stated for this orbit. -/
theorem weightedResponse_ibp {ω : ℝ} (hω : ω ≠ 0) (a : ℝ) (k : ℕ)
    (f f' : ℝ → ℝ) (f0 : ℝ)
    (hf : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 f0))
    (hinfty : Tendsto (fun t => weight ω a k t * f t) atTop (𝓝 0))
    (hnext : IntegrableOn
      (fun t => (k : ℝ) * (weight ω (a + 2 * ω) (k - 1) t * f t)) (Ioi (0 : ℝ)))
    (hproductDerivative : IntegrableOn
      (fun t => (-a * weight ω a k t + (k : ℝ) * weight ω (a + 2 * ω) (k - 1) t) * f t
        + weight ω a k t * f' t) (Ioi (0 : ℝ))) :
    weightedResponse ω a k (fun t => a * f t - f' t) =
      weight ω a k 0 * f0 + (k : ℝ) * weightedResponse ω (a + 2 * ω) (k - 1) f := by
  have hw_zero : Tendsto (weight ω a k) (𝓝[>] (0 : ℝ)) (𝓝 (weight ω a k 0)) :=
    ((weight_smooth ω a k (n := 0)).continuous.continuousAt).continuousWithinAt
  have hibp := integral_Ioi_deriv_mul_eq_sub
    (fun t _ => weight_hasDerivAt hω a t k) hf hproductDerivative
    (hw_zero.mul hzero) hinfty
  unfold weightedResponse
  rw [show (fun t => weight ω a k t * (a * f t - f' t)) =
      (fun t => (k : ℝ) * (weight ω (a + 2 * ω) (k - 1) t * f t)
        - ((-a * weight ω a k t + (k : ℝ) * weight ω (a + 2 * ω) (k - 1) t) * f t
          + weight ω a k t * f' t)) by
        funext t
        ring]
  rw [integral_sub hnext hproductDerivative, hibp, integral_const_mul]
  ring

end

end C187.PassB.ResponseTimeWeight
