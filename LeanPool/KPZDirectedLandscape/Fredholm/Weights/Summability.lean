/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The factorial-weighted Hadamard majorant in the Fredholm series (landscape.tex, line 705). -/

public section

open Filter

namespace KPZDirectedLandscape.Fredholm

/-- The summable coefficient obtained from Hadamard's inequality. -/
@[expose] noncomputable def hadamardMajorant (mass : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) ^ k) * mass ^ k / (k.factorial : ℝ)

private theorem hadamardMajorant_nonneg (mass : ℝ) (hmass : 0 ≤ mass) (n : ℕ) :
    0 ≤ hadamardMajorant mass n := by
  unfold hadamardMajorant
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hmass n)) (Nat.cast_nonneg _)

private theorem hadamardMajorant_succ (mass : ℝ) {n : ℕ} (hn : 0 < n) :
    hadamardMajorant mass (n + 1) =
      hadamardMajorant mass n *
        (mass * Real.sqrt ((1 + 1 / (n : ℝ)) ^ n) / Real.sqrt ((n : ℝ) + 1)) := by
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnSucc : 0 < (n : ℝ) + 1 := by positivity
  have hfactorial : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hbase : (n : ℝ) * (1 + 1 / (n : ℝ)) = (n : ℝ) + 1 := by
    rw [mul_add, mul_one, mul_comm (n : ℝ) (1 / (n : ℝ)), div_mul_cancel₀ _ hnReal.ne']
  have hpower : ((n : ℝ) + 1) ^ n = (n : ℝ) ^ n * (1 + 1 / (n : ℝ)) ^ n := by
    rw [← hbase, mul_pow]
  have hsqrt :
      Real.sqrt (((n : ℝ) + 1) ^ (n + 1)) =
        Real.sqrt ((n : ℝ) ^ n) * Real.sqrt ((1 + 1 / (n : ℝ)) ^ n) *
          Real.sqrt ((n : ℝ) + 1) := by
    rw [pow_succ, Real.sqrt_mul (pow_nonneg hnSucc.le n), hpower,
      Real.sqrt_mul (pow_nonneg hnReal.le n)]
  simp only [hadamardMajorant, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hsqrt, pow_succ mass]
  conv_lhs =>
    arg 2
    rw [← Real.sq_sqrt hnSucc.le]
  field_simp [hfactorial.ne', (Real.sqrt_pos_of_pos hnSucc).ne']

private theorem hadamardMajorant_sqrt_factor_le {n : ℕ} (hn : 0 < n) :
    Real.sqrt ((1 + 1 / (n : ℝ)) ^ n) ≤ Real.sqrt (Real.exp 1) := by
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbase : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  apply Real.sqrt_le_sqrt
  calc
    (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (1 / (n : ℝ)) ^ n :=
      pow_le_pow_left₀ (by positivity) hbase n
    _ = Real.exp 1 := by
      rw [← Real.exp_natCast_mul, mul_comm (n : ℝ), div_mul_cancel₀ _ hnReal.ne']

theorem summable_hadamardMajorant (mass : ℝ) (hmass : 0 ≤ mass) :
    Summable (hadamardMajorant mass) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * mass * Real.sqrt (Real.exp 1)) ^ 2)
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  have hnPos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N).trans hn)
  have hNn : (N : ℝ) ≤ (n : ℝ) + 1 := by
    calc
      (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right 1 N).trans hn)
      _ ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  have hdenom : 2 * mass * Real.sqrt (Real.exp 1) ≤ Real.sqrt ((n : ℝ) + 1) := by
    have h := Real.sqrt_le_sqrt (hN.le.trans hNn)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hsqrtPos : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
  have hfactor :
      mass * Real.sqrt ((1 + 1 / (n : ℝ)) ^ n) / Real.sqrt ((n : ℝ) + 1) ≤ 1 / 2 := by
    apply (div_le_iff₀ hsqrtPos).2
    calc
      mass * Real.sqrt ((1 + 1 / (n : ℝ)) ^ n) ≤ mass * Real.sqrt (Real.exp 1) :=
        mul_le_mul_of_nonneg_left (hadamardMajorant_sqrt_factor_le hnPos) hmass
      _ ≤ 1 / 2 * Real.sqrt ((n : ℝ) + 1) := by linarith only [hdenom]
  rw [Real.norm_of_nonneg (hadamardMajorant_nonneg mass hmass (n + 1)),
    Real.norm_of_nonneg (hadamardMajorant_nonneg mass hmass n),
    hadamardMajorant_succ mass hnPos, mul_comm (1 / 2)]
  exact mul_le_mul_of_nonneg_left hfactor (hadamardMajorant_nonneg mass hmass n)

end KPZDirectedLandscape.Fredholm
