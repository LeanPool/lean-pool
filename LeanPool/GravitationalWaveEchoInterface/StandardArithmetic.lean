/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

/-! # Standard arithmetic for the echo model

Specializes Mathlib's finite-sum and power-convergence lemmas to rationals.
-/

namespace LeanPool.GravitationalWaveEchoInterface

open scoped BigOperators

/-- Sum over an initial interval of natural-number indices. -/
public def rationalRangeSum (f : Nat → Rat) (n : Nat) : Rat :=
  ∑ k ∈ Finset.range n, f k

public theorem rational_range_sum_zero (f : Nat → Rat) : rationalRangeSum f 0 = 0 := by
  simp [rationalRangeSum]

public theorem rational_range_sum_succ (f : Nat → Rat) (n : Nat) :
    rationalRangeSum f (n + 1) = rationalRangeSum f n + f n :=
  Finset.sum_range_succ f n

public theorem rational_range_sum_nonneg {f : Nat → Rat} (h : ∀ k, 0 ≤ f k) (n : Nat) :
    0 ≤ rationalRangeSum f n :=
  Finset.sum_nonneg fun k _ => h k

public theorem rational_range_sum_mul_left (a : Rat) (f : Nat → Rat) (n : Nat) :
    rationalRangeSum (fun k => a * f k) n = a * rationalRangeSum f n :=
  (Finset.mul_sum _ _ _).symm

/-- Geometric sum written with denominator `1 - r`. -/
public theorem rational_geometric_range_sum {r : Rat} (h : r ≠ 1) (n : Nat) :
    rationalRangeSum (fun k => r ^ k) n = (1 - r ^ n) / (1 - r) := by
  rw [rationalRangeSum, geom_sum_eq h]
  rw [← neg_sub (r ^ n) (1 : Rat), ← neg_sub r (1 : Rat), neg_div_neg_eq]

/-- For nonnegative gain below one, some power lies below each positive tolerance. -/
public theorem rational_power_eventually_below {r tolerance : Rat}
    (_hGainNonnegative : 0 ≤ r) (hGainSubunit : r < 1) (hTolerance : 0 < tolerance) :
    ∃ n : Nat, r ^ n < tolerance :=
  exists_pow_lt_of_lt_one hTolerance hGainSubunit

end LeanPool.GravitationalWaveEchoInterface
