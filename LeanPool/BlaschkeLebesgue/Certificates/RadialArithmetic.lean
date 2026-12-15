/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.NormNum

/-!
# Exact rational checker for the eight radial certificate rows

This checker uses the original candidate integers, exact rational arithmetic, and
integer floor. It recomputes the comparisons and lower sums rather than reading a
PASS flag or an endpoint from the reports. Its successful execution is proved by
kernel reduction in the generated row modules.

The result is a finite arithmetic certificate. The geometric cap-integration
theorem needed to apply it to an arbitrary convex body is a separate obligation.
-/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.RadialArithmetic

/-- The radius interval, tangent point and claimed coefficient for one radial certificate. -/
structure Parameters where
  /-- Lower endpoint of the certified radius interval. -/
  lo : ℚ
  /-- Upper endpoint of the certified radius interval. -/
  hi : ℚ
  /-- Point at which the linear comparison is tangent to the radial response. -/
  tangentPoint : ℚ
  /-- The lower volume coefficient claimed for all radii in the interval. -/
  expectedCoefficient : ℚ

/-- Denominator of the uniform rational parameter grid on the circle. -/
def gridSize : ℕ := 4096
/-- Denominator used to turn a candidate integer into a rational. -/
def candidateScale : ℚ := 1000000000000
/-- Denominator used to round ring contributions downward before summation. -/
def roundingScale : ℚ := 1000000000000000000

/-- Lower value of `1 - R^2` over the certified radius interval. -/
def parameterM (p : Parameters) : ℚ := 1 - p.hi ^ 2

/-- Slope of the comparison tangent in the cubic parameter. -/
def parameterA (p : Parameters) : ℚ :=
  2 * (p.tangentPoint ^ 2 + 3 * parameterM p) /
    (3 * (p.tangentPoint ^ 2 + parameterM p) ^ 2)

/-- Intercept of the comparison tangent in the cubic parameter. -/
def parameterB (p : Parameters) : ℚ :=
  2 * p.tangentPoint ^ 3 / (p.tangentPoint ^ 2 + parameterM p) -
    parameterA p * p.tangentPoint ^ 3

/-- Difference between the comparison tangent and the rational radial response. -/
def tangentGap (p : Parameters) (x : ℚ) : ℚ :=
  parameterA p * x ^ 3 + parameterB p - 2 * x ^ 3 / (x ^ 2 + parameterM p)

/-- Cosine of the k-th circle grid point from the tangent half-angle parametrization. -/
def cosine (k : ℕ) : ℚ :=
  ((gridSize : ℚ) ^ 2 - (k : ℚ) ^ 2) / ((gridSize : ℚ) ^ 2 + (k : ℚ) ^ 2)

/-- Sine of the k-th circle grid point from the tangent half-angle parametrization. -/
def sine (k : ℕ) : ℚ :=
  2 * gridSize * k / ((gridSize : ℚ) ^ 2 + (k : ℚ) ^ 2)

/-- Cosine of the angle between consecutive grid points. -/
def stepCosine (k : ℕ) : ℚ :=
  let a : ℚ := (gridSize : ℚ) ^ 2 + (k : ℚ) * ((k : ℚ) - 1)
  (a ^ 2 - (gridSize : ℚ) ^ 2) / (a ^ 2 + (gridSize : ℚ) ^ 2)

/-- Sine of the angle between consecutive grid points. -/
def stepSine (k : ℕ) : ℚ :=
  let a : ℚ := (gridSize : ℚ) ^ 2 + (k : ℚ) * ((k : ℚ) - 1)
  2 * gridSize * a / (a ^ 2 + (gridSize : ℚ) ^ 2)

/-- The rational threshold used to transfer geometric separation to the grid checks. -/
def separationThreshold (p : Parameters) : ℚ :=
  let eta := 1 / (2 * p.lo ^ 2) - 1
  4 * eta ^ 2 / (1 - eta) - 1

/-- Check that a candidate at or above the tangent point obeys the step bound. -/
def positiveStep (p : Parameters) (k : ℕ) (previous x : ℚ) : Bool :=
  let t := x ^ 2 + parameterM p
  let d := 4 * x ^ 2 - t ^ 2
  let b := previous * stepCosine k - x
  decide (p.tangentPoint < x ∧ x < previous ∧ 0 ≤ d ∧ 0 < b ∧
    previous ^ 2 * d * stepSine k ^ 2 ≤ t ^ 2 * b ^ 2 ∧
    separationThreshold p < cosine k ^ 2 - sine k ^ 2 ∧ 0 ≤ tangentGap p x)

/-- Check that a candidate at or below the tangent point obeys the step bound. -/
def negativeStep (p : Parameters) (k : ℕ) (previous z : ℚ) : Bool :=
  decide (previous ≤ z ∧ z ≤ p.tangentPoint ∧ 0 ≤ z + p.lo * cosine k ∧
    1 - p.lo ^ 2 * sine k ^ 2 ≤ (z + p.lo * cosine k) ^ 2 ∧
    separationThreshold p < cosine k ^ 2 - sine k ^ 2 ∧ 0 ≤ tangentGap p z)

/-- Check the positive candidate list recursively, retaining the previous grid candidate. -/
def positiveChecks (p : Parameters) (k : ℕ) (previous : ℚ) : List ℕ → Bool
  | [] => true
  | x :: xs => positiveStep p k previous (x / candidateScale) &&
      positiveChecks p (k + 1) (x / candidateScale) xs

/-- Check the negative candidate list recursively, retaining the previous grid candidate. -/
def negativeChecks (p : Parameters) (k : ℕ) (previous : ℚ) : List ℕ → Bool
  | [] => true
  | z :: zs => negativeStep p k previous (z / candidateScale) &&
      negativeChecks p (k + 1) (z / candidateScale) zs

/-- Exact tangent-gap contribution of one grid ring before fixed-point rounding. -/
def ringTerm (p : Parameters) (k x : ℕ) : ℚ :=
  (cosine (k - 1) - cosine k) * tangentGap p (x / candidateScale)

/-- Round a scaled ring contribution downward to a signed integer. -/
def roundedTerm (p : Parameters) (k x : ℕ) : ℤ :=
  (roundingScale * ringTerm p k x).floor

/-- Sum the integer lower contributions over consecutive grid rings. -/
def roundedSum (p : Parameters) (k : ℕ) : List ℕ → ℤ
  | [] => 0
  | x :: xs => roundedTerm p k x + roundedSum p (k + 1) xs

/-- The rational lower volume coefficient recomputed from both lists of candidates. -/
def coefficient (p : Parameters) (positive negative : List ℕ) : ℚ :=
  (2 / 3 - 4 * parameterB p +
    8 * ((roundedSum p 1 positive + roundedSum p 1 negative : ℤ) : ℚ) / roundingScale) /
      (3 * parameterA p - 2)

/-- Mathlib proves this terminating decimal is smaller than real pi. -/
def piLower : ℚ := 314159265358979323846 / 100000000000000000000

/-- Verify radius and tangent parameters, both candidate lists, and the claimed lower
coefficient. -/
def checkRow (p : Parameters) (positive negative : List ℕ) : Bool :=
  decide (3 / 5 ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ 60849 / 100000 ∧
      5 / 8 ≤ parameterM p ∧ 1 - p.lo < p.tangentPoint ∧ p.tangentPoint < p.lo ∧
      1 / 3 < p.lo ^ 2 ∧ 0 < 3 * parameterA p - 2 ∧
      0 < positive.length ∧ positive.length < gridSize ∧
      0 < negative.length ∧ negative.length < gridSize) &&
    positiveChecks p 1 p.lo positive && negativeChecks p 1 0 negative &&
    decide (coefficient p positive negative = p.expectedCoefficient ∧
      0 < coefficient p positive negative ∧
      4144109 / 10000000 < piLower * coefficient p positive negative)

/-- Every rounded ring contribution is a conservative lower bound. -/
theorem roundedTerm_le (p : Parameters) (k x : ℕ) :
    (roundedTerm p k x : ℚ) / roundingScale ≤ ringTerm p k x := by
  apply (div_le_iff₀ (by norm_num [roundingScale])).2
  simpa only [roundedTerm, mul_comm] using Rat.floor_le (roundingScale * ringTerm p k x)

end BlaschkeLebesgue.Certificates.RadialArithmetic
