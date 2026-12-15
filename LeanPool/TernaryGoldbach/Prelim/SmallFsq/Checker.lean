/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Sqrt

/-! # Rational certificates for the small squarefree-sum bound -/

@[expose] public section

open Finset

namespace TernaryGoldbach.Prelim.Small

/-- Check square divisors up to 56 and no larger than the square root of the input. -/
def sqCheck (m : ℕ) : Bool :=
  m != 0 && (List.range' 2 (min 56 m.sqrt - 1)).all (fun d => m % (d * d) != 0)

/-- Rational indicator of the positive squarefree integers in the tested range. -/
def cq (m : ℕ) : ℚ := if sqCheck m then 1 else 0

/-- Truncation point for the reciprocal-square tail estimate. -/
def Mn (n : ℕ) : ℕ := if n = 2 then 3000 else 400

/-- The rational count of positive squarefree integers up to the given index. -/
def Qc (n : ℕ) : ℚ := ∑ m ∈ range (n + 1), cq m

/-- The rational approximation to the weighted squarefree sum. -/
def Sc (n : ℕ) : ℚ :=
  ∑ k ∈ range (Mn n - n), cq (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℚ) ^ 2 + 1 / (Mn n : ℚ)

/-- Check the rational inequalities required at the given integer endpoint. -/
def chkN (n : ℕ) : Bool :=
  decide (Qc n + (n : ℚ) ^ 2 / 2 * Sc n ≤ 127 / 100 * n) &&
    decide (Qc n + ((n : ℚ) + 1) ^ 2 / 2 * Sc n ≤ 127 / 100 * (n + 1))

end TernaryGoldbach.Prelim.Small
