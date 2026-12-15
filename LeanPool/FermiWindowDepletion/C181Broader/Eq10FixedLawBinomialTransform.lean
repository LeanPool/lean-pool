/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Nat.Choose.Sum

/-! The existing count measure, without generating or replacing any law.
This yields its full probability-generating function from its own integrated
factorial moments. The analytic estimate can subsequently be supplied by the
proved, physically normalized Fermi factorial coefficients. -/
public section
noncomputable section
open MeasureTheory Filter Set Finset
namespace C181Broader

theorem eq10FixedLaw_binomial_pgf (ρ : Measure ℕ) (a : ℝ)
    (hi : ∀ n : ℕ, Integrable (fun k : ℕ => (k.choose n : ℝ)) ρ)
    (hs : Summable (fun n : ℕ => ‖a‖^n * ∫ k : ℕ, (k.choose n : ℝ) ∂ρ)) :
    HasSum (fun n : ℕ => a^n * ∫ k : ℕ, (k.choose n : ℝ) ∂ρ)
      (∫ k : ℕ, (1 + a)^k ∂ρ) := by
  let f := fun (n k : ℕ) => a^n * (k.choose n : ℝ)
  have hf (n : ℕ) : Integrable (f n) ρ := (hi n).const_mul _
  have hn (n : ℕ) : (∫ k, ‖f n k‖ ∂ρ) = ‖a‖^n * ∫ k : ℕ, (k.choose n : ℝ) ∂ρ := by
    simp only [f, norm_mul, norm_pow, Real.norm_natCast, integral_const_mul]
  have he (k : ℕ) : HasSum (fun n => f n k) ((1 + a)^k) := by
    have eq : (1 + a)^k = ∑ n ∈ range (k + 1), f n k := by
      simp only [add_comm 1 a, add_pow, one_pow, mul_one, f]
    rw [eq]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    have hkn : k < n := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
    simp only [f, Nat.choose_eq_zero_of_lt hkn, Nat.cast_zero, mul_zero]
  have q := hasSum_integral_of_summable_integral_norm hf (by simpa only [hn] using hs)
  simpa only [f, integral_const_mul, fun k => (he k).tsum_eq] using q

end C181Broader
