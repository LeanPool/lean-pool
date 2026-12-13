/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! The elementary beta integral in equation (28). -/

public section
open MeasureTheory intervalIntegral
namespace IrregularRegular

private theorem beta_nat (a b : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b) =
      (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    rw [Nat.add_zero, Nat.factorial_succ]
    push_cast
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    rw [integral_pow]
    have ha : (a.factorial : ℝ) ≠ 0 := by positivity
    have hs : (a : ℝ) + 1 ≠ 0 := by positivity
    simp [zero_pow (Nat.succ_ne_zero a)]
    field_simp
  | succ b ih =>
    let u : ℝ → ℝ := fun x => (1 - x) ^ (b + 1)
    let v : ℝ → ℝ := fun x => x ^ (a + 1) / ((a : ℝ) + 1)
    let du : ℝ → ℝ := fun x => -((b : ℝ) + 1) * (1 - x) ^ b
    have ha : (a : ℝ) + 1 ≠ 0 := by positivity
    have hu (x : ℝ) : HasDerivAt u (du x) x := by
      have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow (b + 1)
      change HasDerivAt u ((↑(b + 1) : ℝ) * (1 - x) ^ (b + 1 - 1) * (0 - 1)) x at h
      convert h using 1
      simp [du]
      ring
    have hv (x : ℝ) : HasDerivAt v (x ^ a) x := by
      convert ((hasDerivAt_id x).pow (a + 1)).div_const ((a : ℝ) + 1) using 1 <;>
        simp [v, mul_comm, ha]
    have hu' : IntervalIntegrable du volume 0 1 := by
      apply Continuous.intervalIntegrable
      dsimp [du]
      fun_prop
    have hv' : IntervalIntegrable (fun x : ℝ => x ^ a) volume 0 1 :=
      (continuous_id.pow a).intervalIntegrable _ _
    have H := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (fun x _ => (hu x).continuousAt.continuousWithinAt)
      (fun x _ => (hv x).continuousAt.continuousWithinAt)
      (fun x _ => hu x) (fun x _ => hv x) hu' hv'
    have H' : (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1)) =
        (((b : ℝ) + 1) / ((a : ℝ) + 1)) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      have hfun (x : ℝ) : du x * v x =
          (-(((b : ℝ) + 1) / ((a : ℝ) + 1))) * (x ^ (a + 1) * (1 - x) ^ b) := by
        dsimp [du, v]
        ring
      simp only [hfun, intervalIntegral.integral_const_mul] at H
      simp only [u, v, sub_self, zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a),
        zero_div, zero_mul, mul_zero, sub_zero, zero_sub, neg_mul, neg_neg] at H
      simpa only [mul_comm] using H
    rw [H', ih (a + 1), show a + (b + 1) + 1 = a + 1 + b + 1 by omega]
    rw [Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    field_simp

/-- Averaging the mass at `k` of `Binomial(d,x)` over `0 ≤ x ≤ 1` gives `1/(d+1)`. -/
theorem integrated_binomial_mass (d k : ℕ) (hk : k ≤ d) :
    (∫ x in (0 : ℝ)..1, (d.choose k : ℝ) * (x ^ k * (1 - x) ^ (d - k))) =
      1 / ((d : ℝ) + 1) := by
  rw [intervalIntegral.integral_const_mul, beta_nat, Nat.add_sub_of_le hk, Nat.factorial_succ]
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_factorial_mul_factorial hk)
  push_cast at h ⊢
  have hh : (d.factorial : ℝ) ≠ 0 := by positivity
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination h

end IrregularRegular
