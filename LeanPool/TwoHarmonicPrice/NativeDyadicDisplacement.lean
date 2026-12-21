/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The dyadic passage in C201 Appendix B equation (11)

This module consumes the midpoint doubling and an actual small-time moment
majorant. It does not supply the stationary diffusion or either premise.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace C201.AppendixB

/-- Iterating the midpoint estimate on the literal halved time interval. -/
theorem dyadicDisplacement_iterate (G : ℝ → ℝ) {s : ℝ} (hs : 0 < s)
    (doubling : ∀ t : ℝ, 0 < t → G (2 * t) ≤ 2 * G t) (n : ℕ) :
    G s ≤ (2 : ℝ) ^ n * G (s / (2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < (2 : ℝ) ^ n := by positivity
    have hq : 0 < (2 : ℝ) ^ (n + 1) := by positivity
    have hh := doubling (s / (2 : ℝ) ^ (n + 1)) (div_pos hs hq)
    have he : 2 * (s / (2 : ℝ) ^ (n + 1)) = s / (2 : ℝ) ^ n := by
      rw [pow_succ]
      field_simp
    rw [he] at hh
    calc
      G s ≤ (2 : ℝ) ^ n * G (s / (2 : ℝ) ^ n) := ih
      _ ≤ (2 : ℝ) ^ n * (2 * G (s / (2 : ℝ) ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left hh hp.le
      _ = (2 : ℝ) ^ (n + 1) * G (s / (2 : ℝ) ^ (n + 1)) := by
        rw [pow_succ]
        ring

/-- Any genuine small-time majorant with the correct normalized limit gives
(11) after midpoint doubling. Only eventual bounds on the shrinking times
are required; no rate or differentiability of G is assumed. -/
theorem dyadicDisplacement_bound (G U : ℝ → ℝ) {s a : ℝ} (hs : 0 < s)
    (doubling : ∀ t : ℝ, 0 < t → G (2 * t) ≤ 2 * G t)
    (majorant : ∀ᶠ n : ℕ in atTop, G (s / (2 : ℝ) ^ n) ≤ U (s / (2 : ℝ) ^ n))
    (smallTime : Tendsto (fun n : ℕ => U (s / (2 : ℝ) ^ n) / (s / (2 : ℝ) ^ n)) atTop (𝓝 a)) :
    G s ≤ a * s := by
  have hlim := smallTime.const_mul s
  have hevent : ∀ᶠ n : ℕ in atTop, G s ≤ s * (U (s / (2 : ℝ) ^ n) / (s / (2 : ℝ) ^ n)) := by
    filter_upwards [majorant] with n hn
    have hp : 0 < (2 : ℝ) ^ n := by positivity
    have hbound :=
      (dyadicDisplacement_iterate G hs doubling n).trans (mul_le_mul_of_nonneg_left hn hp.le)
    have he :
      (2 : ℝ) ^ n * U (s / (2 : ℝ) ^ n) = s * (U (s / (2 : ℝ) ^ n) / (s / (2 : ℝ) ^ n)) := by
      field_simp [hs.ne', hp.ne']
    exact he ▸ hbound
  have h := ge_of_tendsto hlim hevent
  simpa only [mul_comm s a] using h

/-- The actual drift-and-bracket remainder used in the shorter proof of (11)
is negligible after division by the time. -/
theorem dyadicDisplacement_drift_majorant (s a C D : ℝ) :
    Tendsto (fun n : ℕ => a + C * Real.sqrt (s / (2 : ℝ) ^ n) + D * (s / (2 : ℝ) ^ n)) atTop
      (𝓝 a) := by
  have hh : Tendsto (fun n : ℕ => s / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hpow :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)
    have hmul := hpow.const_mul s
    simpa only [div_pow, one_pow, div_eq_mul_inv, one_mul, mul_zero, inv_pow] using hmul
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hh
  have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have h := (ha.add (hsqrt.const_mul C)).add (hh.const_mul D)
  simpa only [Function.comp_def, Real.sqrt_zero, mul_zero, add_zero] using h

end C201.AppendixB
