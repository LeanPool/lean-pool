/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PassBResponseTimeWeight

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! The Pass B weak inverse once the analytic premises hold on the selected test space. -/

@[expose] public section

namespace C187.PassB.ResponseTimeWeight

open Filter Set MeasureTheory
open Mehler
open scoped Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Increasing frequency factors acting on tests via the dual displacement generator.
The innermost factor has the largest frequency. -/
def dualFactors (ω a : ℝ) (Lstar : V →ₗ[ℝ] V) : ℕ → V → V
  | 0, φ => φ
  | n + 1, φ =>
      let ψ := dualFactors ω (a + 2 * ω) Lstar n φ
      a • ψ - Lstar ψ

/-- A scalar pairing of the response obeys the printed inverse polynomial and
its `k!` coefficient if the test pairing differentiates by the dual generator
and satisfies the stated integrability and boundary conditions. -/
theorem weightedResponse_inverse {ω : ℝ} (hω : 0 < ω) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (Lstar : V →ₗ[ℝ] V) (pairing : V →ₗ[ℝ] (ℝ → ℝ)) (φ : V)
    (hgen : ∀ ψ t, 0 < t → HasDerivAt (pairing ψ) (pairing (Lstar ψ) t) t)
    (hzero : ∀ ψ, Tendsto (pairing ψ) (𝓝[>] (0 : ℝ)) (𝓝 (pairing ψ 0)))
    (hinfty : ∀ b > 0, ∀ (n : ℕ) ψ,
      Tendsto (fun t => weight ω b n t * pairing ψ t) atTop (𝓝 0))
    (hnext : ∀ b > 0, ∀ (n : ℕ) ψ, IntegrableOn
      (fun t => (n : ℝ) * (weight ω (b + 2 * ω) (n - 1) t * pairing ψ t)) (Ioi (0 : ℝ)))
    (hproductDerivative : ∀ b > 0, ∀ (n : ℕ) ψ, IntegrableOn
      (fun t => (-b * weight ω b n t + (n : ℝ) * weight ω (b + 2 * ω) (n - 1) t)
        * pairing ψ t + weight ω b n t * pairing (Lstar ψ) t) (Ioi (0 : ℝ))) :
    weightedResponse ω a k (pairing (dualFactors ω a Lstar (k + 1) φ)) =
      (k.factorial : ℝ) * pairing φ 0 := by
  induction k generalizing a with
  | zero =>
    have hpair : pairing (dualFactors ω a Lstar 1 φ) =
        fun t => a * pairing φ t - pairing (Lstar φ) t := by
      funext t
      simp [dualFactors]
    rw [hpair]
    simpa [weight_zero_time] using
      weightedResponse_ibp (ne_of_gt hω) a 0 (pairing φ) (pairing (Lstar φ)) (pairing φ 0)
        (fun t ht => hgen φ t ht) (hzero φ) (hinfty a ha 0 φ) (hnext a ha 0 φ)
        (hproductDerivative a ha 0 φ)
  | succ k ih =>
    let ψ := dualFactors ω (a + 2 * ω) Lstar (k + 1) φ
    have hpair : pairing (dualFactors ω a Lstar (k + 2) φ) =
        fun t => a * pairing ψ t - pairing (Lstar ψ) t := by
      funext t
      simp [dualFactors, ψ]
    rw [hpair,
      weightedResponse_ibp (ne_of_gt hω) a (k + 1) (pairing ψ) (pairing (Lstar ψ))
        (pairing ψ 0) (fun t ht => hgen ψ t ht) (hzero ψ) (hinfty a ha (k + 1) ψ)
        (hnext a ha (k + 1) ψ) (hproductDerivative a ha (k + 1) ψ)]
    simp only [weight_zero_time, Nat.add_one_ne_zero, ite_false, zero_mul,
        zero_add, Nat.add_sub_cancel]
    change ((k + 1 : ℕ) : ℝ) *
      weightedResponse ω (a + 2 * ω) k
        (pairing (dualFactors ω (a + 2 * ω) Lstar (k + 1) φ)) =
      ((k + 1).factorial : ℝ) * pairing φ 0
    rw [ih (by positivity)]
    simp [Nat.factorial_succ, mul_assoc]

private theorem weighted_bound {ω a t C : ℝ} (hω : 0 < ω) (ht : 0 < t)
    (_hC : 0 ≤ C) {y : ℝ} (hy : ‖y‖ ≤ C) (n : ℕ) :
    ‖weight ω a n t * y‖ ≤ ((2 * ω)⁻¹ ^ n * C) * Real.exp (-a * t) := by
  have hs : 0 < scale ω t := scale_pos hω ht
  have hsmax : scale ω t ≤ (2 * ω)⁻¹ := by
    unfold scale
    rw [← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) (by positivity)
  have hp := pow_le_pow_left₀ hs.le hsmax n
  rw [norm_mul, weight, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (-a * t) * ((2 * ω)⁻¹ ^ n) * C := by gcongr
    _ = _ := by ring

private theorem weighted_integrable {ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) (n : ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t > 0, ‖f t‖ ≤ C) :
    IntegrableOn (fun t => weight ω a n t * f t) (Ioi 0) := by
  have hw : Continuous (weight ω a n) := by
    unfold weight scale
    fun_prop
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul
      ((2 * ω)⁻¹ ^ n * C)) ((hw.continuousOn.mul hf).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  exact weighted_bound hω ht hC (hbound t ht) n

private theorem weighted_tendsto_zero {ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) (n : ℕ)
    {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ t > 0, ‖f t‖ ≤ C) :
    Tendsto (fun t => weight ω a n t * f t) atTop (𝓝 0) := by
  have hExp : Tendsto (fun t => Real.exp (-a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hExp.const_mul ((2 * ω)⁻¹ ^ n * C))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact weighted_bound hω ht hC (hbound t ht) n

/-- For bounded positive-time test pairings, the exponential response weight supplies
all improper integrability and infinity endpoints. The weak generator identity
and the initial value of the exact pairing are the remaining analytic premises. -/
theorem weightedResponse_inverse_of_bounded_pairing {ω : ℝ} (hω : 0 < ω) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (Lstar : V →ₗ[ℝ] V) (pairing : V →ₗ[ℝ] (ℝ → ℝ)) (φ : V)
    (hgen : ∀ ψ t, 0 < t → HasDerivAt (pairing ψ) (pairing (Lstar ψ) t) t)
    (hzero : ∀ ψ, Tendsto (pairing ψ) (𝓝[>] (0 : ℝ)) (𝓝 (pairing ψ 0)))
    (hbound : ∀ ψ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0, ‖pairing ψ t‖ ≤ C) :
    weightedResponse ω a k (pairing (dualFactors ω a Lstar (k + 1) φ)) =
      (k.factorial : ℝ) * pairing φ 0 := by
  have hInt (b : ℝ) (hb : 0 < b) (n : ℕ) (ψ : V) :
      IntegrableOn (fun t => weight ω b n t * pairing ψ t) (Ioi 0) := by
    obtain ⟨C, hC, hc⟩ := hbound ψ
    exact weighted_integrable hω hb n
      (fun t ht => (hgen ψ t ht).continuousAt.continuousWithinAt) hC hc
  apply weightedResponse_inverse hω ha k Lstar pairing φ hgen hzero
  · intro b hb n ψ
    obtain ⟨C, hC, hc⟩ := hbound ψ
    exact weighted_tendsto_zero hω hb n hC hc
  · intro b hb n ψ
    exact (hInt (b + 2 * ω) (by positivity) (n - 1) ψ).const_mul (n : ℝ)
  · intro b hb n ψ
    have h := ((((hInt b hb n ψ).const_mul (-b)).add
      ((hInt (b + 2 * ω) (by positivity) (n - 1) ψ).const_mul (n : ℝ))).add
      (hInt b hb n (Lstar ψ)))
    apply h.congr
    filter_upwards [] with t
    simp only [Pi.add_apply]
    ring

end C187.PassB.ResponseTimeWeight
