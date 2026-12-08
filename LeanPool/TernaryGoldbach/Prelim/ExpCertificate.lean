/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Rational exponential bounds for numerical certificates
-/

@[expose] public section

open Finset

namespace TernaryGoldbach.Prelim.Small

/-- `T(f) = ∑_{i<12} f^i/i!`. -/
def T12 (f : ℚ) : ℚ := ∑ i ∈ range 12, f ^ i / (i.factorial : ℚ)

/-- `e_lo^a` with `e_lo = 2.7182818283`, from natural-number powers. -/
def ELpow (a : ℕ) : ℚ := ((27182818283 ^ a : ℕ) : ℚ) / ((10 ^ (10 * a) : ℕ) : ℚ)

/-- The check `L < e_lo^a · T(f)` where `(cN/cD) n = a + f`. -/
def chkStep (cN cD n L : ℕ) : Bool :=
  decide (((L : ℕ) : ℚ) < ELpow (cN * n / cD) * T12 (((cN * n % cD : ℕ) : ℚ) / cD))

/-- Checks `chkStep` at `n+1, …, n+k`, carrying `L = lcm(1, …, n)`. -/
def loop (cN cD : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, L =>
    chkStep cN cD (n + 1) (Nat.lcm L (n + 1)) && loop cN cD k (n + 1) (Nat.lcm L (n + 1))

/-- `e_hi^a` with `e_hi = 2.7182818286 > e`. -/
def EHpow (a : ℕ) : ℚ := ((27182818286 ^ a : ℕ) : ℚ) / ((10 ^ (10 * a) : ℕ) : ℚ)

/-- An upper bound for `e^f`, `0 ≤ f ≤ 1`: `∑_{i<12} f^i/i! + f^12 · 13/(12! · 12)`. -/
def T12up (f : ℚ) : ℚ := T12 f + f ^ 12 * (13 / ((Nat.factorial 12 : ℚ) * 12))

/-- The check `e_hi^a · T12up(f) ≤ L` where `cN/cD = a + f`. -/
def chkLow (cN cD L : ℕ) : Bool :=
  decide (EHpow (cN / cD) * T12up (((cN % cD : ℕ) : ℚ) / cD) ≤ ((L : ℕ) : ℚ))

end TernaryGoldbach.Prelim.Small
