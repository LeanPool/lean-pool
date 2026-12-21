/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Uniform estimates for prefixes inside a dyadic prime sum

Choose the distance from the critical line as the reciprocal of the logarithm
of the enlarged conductor. The last logarithm in the Perron error is kept
separate and absorbed in partial summation.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist
open Finset

/-- A coefficient dominated by von Mangoldt loses at most the total weight of higher
prime powers when the sum is restricted to primes. -/
theorem norm_prime_sum_le_full {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ Λ n)
    {x : ℕ} (hx : 1 ≤ x) :
    ‖∑ n ∈ Icc 1 x with n.Prime, c n‖ ≤
      ‖∑ n ∈ Icc 1 x, c n‖ + 2 * Real.sqrt x * Real.log x := by
  have h := Chebyshev.psi_sub_theta_le (x := (x : ℝ)) (by exact_mod_cast hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  have hSplit := sum_filter_add_sum_filter_not (Icc 1 x) Nat.Prime c
  rw [eq_sub_of_add_eq hSplit]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  exact (norm_sum_le_of_le _ fun n _ => hc n).trans h

/-- The logarithm controlling conductor, archimedean twist and endpoint together. -/
def conductorLog (N : ℕ) (u X : ℝ) : ℝ := Real.log (4 * (N : ℝ) * (1 + |u|) * (X + 6))

theorem conductorLog_base {N : ℕ} [NeZero N] (u : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    16 ≤ 4 * (N : ℝ) * (1 + |u|) * (X + 6) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hNu : 4 ≤ 4 * (N : ℝ) * (1 + |u|) := by nlinarith [abs_nonneg u]
  nlinarith

theorem two_le_conductorLog {N : ℕ} [NeZero N] (u : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    2 ≤ conductorLog N u X := by
  have h16 : Real.log 16 ≤ conductorLog N u X :=
    Real.log_le_log (by norm_num) (conductorLog_base u hX)
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h16
  norm_num at h16
  linarith [Real.log_two_gt_d9]

theorem conductorLog_prefix {N : ℕ} [NeZero N] (u : ℝ) {x X : ℝ} (hx : 1 ≤ x) (hxX : x ≤ X) :
    2880 / (conductorLog N u X)⁻¹ ^ 2 * (x + 1) ^ (1 / 2 + (conductorLog N u X)⁻¹) *
        Real.log (4 * (N : ℝ) * (1 + |u|) * (x + 1 + 5)) * Real.log (x + 1 + 5) +
      2 * Real.sqrt x * Real.log x ≤
      9000 * Real.sqrt (X + 1) * (conductorLog N u X) ^ 3 * Real.log (X + 6) := by
  have hx0 : 0 < x := by linarith
  have hX0 : 0 < X := by linarith
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  set U := 4 * (N : ℝ) * (1 + |u|) * (X + 6)
  set L := conductorLog N u X
  have hL : 2 ≤ L := two_le_conductorLog u (hx.trans hxX)
  have hL0 : 0 < L := by linarith
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hNu : 4 ≤ 4 * (N : ℝ) * (1 + |u|) := by nlinarith [abs_nonneg u]
  have hxU : x + 1 ≤ U := by unfold U; nlinarith
  have hpow : (x + 1) ^ (1 / 2 + L⁻¹) ≤ Real.sqrt (X + 1) * 3 := by
    rw [Real.rpow_add (by linarith), ← Real.sqrt_eq_rpow]
    refine mul_le_mul (Real.sqrt_le_sqrt (by linarith)) ?_ (by positivity) (by positivity)
    exact (Real.rpow_le_rpow (by linarith) hxU (by positivity)).trans
      (Real.rpow_inv_log_le_exp_one.trans Real.exp_one_lt_three.le)
  have hlog : Real.log (4 * (N : ℝ) * (1 + |u|) * (x + 1 + 5)) ≤ L :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hlog₀ : 0 ≤ Real.log (4 * (N : ℝ) * (1 + |u|) * (x + 1 + 5)) :=
    Real.log_nonneg (by nlinarith)
  have hlog₁ : 0 ≤ Real.log (x + 1 + 5) := Real.log_nonneg (by linarith)
  have hlog₂ : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog₃ : 0 ≤ Real.log (X + 6) := Real.log_nonneg (by linarith)
  have hmain : 2880 / L⁻¹ ^ 2 * (x + 1) ^ (1 / 2 + L⁻¹) *
        Real.log (4 * (N : ℝ) * (1 + |u|) * (x + 1 + 5)) * Real.log (x + 1 + 5) ≤
      8640 * Real.sqrt (X + 1) * L ^ 3 * Real.log (X + 6) := by
    calc
      _ ≤ 2880 / L⁻¹ ^ 2 * (Real.sqrt (X + 1) * 3) * L * Real.log (X + 6) := by
        refine mul_le_mul ?_ (Real.log_le_log (by linarith) (by linarith)) hlog₁ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hlog hlog₀ (by positivity)
      _ = _ := by rw [inv_pow, div_inv_eq_mul]; ring
  have hpowers : 2 * Real.sqrt x * Real.log x ≤
      360 * Real.sqrt (X + 1) * L ^ 3 * Real.log (X + 6) := by
    have hc : 2 ≤ 360 * L ^ 3 := by
      have hL₃ : (2 : ℝ) ^ 3 ≤ L ^ 3 := by gcongr
      linarith
    rw [mul_right_comm (360 : ℝ)]
    exact mul_le_mul (mul_le_mul hc (Real.sqrt_le_sqrt (by linarith)) (by positivity)
      (by positivity)) (Real.log_le_log (by linarith) (by linarith)) hlog₂ (by positivity)
  exact le_trans (add_le_add hmain hpowers) (le_of_eq (by ring))

theorem dyadic_log_le {Q : ℝ} (hQ : 2 ≤ Q) : Real.log (2 * Q + 6) ≤ 4 * Real.log Q := by
  have hQ0 : 0 < Q := by linarith
  have hp : 2 * Q + 6 ≤ Q ^ 4 := by
    have h2 : 4 ≤ Q ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Q ^ 2 - 4)]
  have h := Real.log_le_log (by linarith) hp
  rw [Real.log_pow] at h
  norm_num at h
  exact h

end Chowla.PrimeTwist
