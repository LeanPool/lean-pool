/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ClearEval
public import LeanPool.OrdinaryChowla.PrimeTwist.WindowExtension

/-!
# Recovering central coefficient errors from real comparisons

The physical comparison polynomial has degree bounded by the supplied
coordinate and right-factor degrees. Its coefficients follow from a
bound on the original short window.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N : ℕ} {z w : ℕ → ℝ} {p q : ℕ} {D : ℕ → ℤ} {H c r Z : ℝ}

/-- Physical left side of the comparison after subtracting its right
polynomial in the original time variable. -/
def centralDiff (N : ℕ) (z w : ℕ → ℝ) (p q : ℕ) (D : ℕ → ℤ) : ℝ[X] :=
  ∑ i ∈ range (N + 1), C ((q : ℝ) ^ i * z i - (p : ℝ) ^ i * w i - D i) * X ^ i

theorem centralDiff_degree (N : ℕ) (z w : ℕ → ℝ) (p q : ℕ) (D : ℕ → ℤ) :
    (centralDiff N z w p q D).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem centralDiff_eval (N : ℕ) (z w : ℕ → ℝ) (p q : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    (centralDiff N z w p q D).eval t =
      coeffEval N z (q * t) - coeffEval N w (p * t) - rightEval N D t := by
  rw [centralDiff, eval_finsetSum, rightEval, coeffEval, coeffEval, coeffEval,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow, mul_pow]
  ring

theorem centralDiff_bound (hh : 0 ≤ H) (hr : 1 ≤ r)
    (hv : ∀ t : ℝ, |t - c| ≤ r →
      |coeffEval N z (q * t) - coeffEval N w (p * t) - rightEval N D t| ≤ H)
    (hc : (N : ℝ) + |c| ≤ Z) (hZ : 1 ≤ Z) {i : ℕ} (hi : i ≤ N) :
    |(q : ℝ) ^ i * z i - (p : ℝ) ^ i * w i - D i| ≤ remoteCost N Z H := by
  have he := window_coeff (centralDiff_degree N z w p q D) hh hr
    (fun s hs => by rw [centralDiff_eval]; exact hv s hs) hc hZ hi
  simpa only [centralDiff, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, mem_range, Nat.lt_succ_of_le hi, ite_true] using he

end Chowla.PrimeTwist.Spectrum
