/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.ClippedHullSecantComputation

/-! The completion contribution needed by the final volume bound in each radius interval. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.CompletionBudget

open FixedPoint ClippedHull

/-- Rational bound on the completion contribution as a function of the total deficit. -/
def average (A : ℚ) : ℚ :=
  min (427 / 200000) (133 / 2000 * A - 579 / 200000)

/-- Interpret a signed fixed-point integer as a rational number at precision `p`. -/
def dyadic (p : ℕ) (v : ℤ) : ℚ := (v : ℚ) / (2 : ℚ) ^ p

/-- The total deficit lower bound at the high endpoint of a radius bucket. -/
def deficitLower (i : ℕ) : ℚ := 16 * (3 / 8 - radiusSquaredCut (i + 1) 512)

/-- Check the combination of hull and completion budgets over one radius bucket. -/
def bucketCheck (i : ℕ) : Bool :=
  match secantEvaluation 128 64 i 512 with
  | none => false
  | some (slope, margin) =>
    let A := deficitLower i
    let old : ℚ := 8 / 23 * (3 * (153 / 100000) + (-601 / 100000 + 2 * (317 / 20000)) * A)
    slope.positiveCheck && margin.positiveCheck &&
      decide (old - 24 / 23 * average A < dyadic 128 margin.lo)

end BlaschkeLebesgue.Certificates.CompletionBudget
