/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.ExpressionComputation

/-!
# Executable projective quadrature primitives

The checker and its soundness proof use the same activity test and fixed-point
spatial grid operations.
-/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.ProjectiveCell

open FixedPoint ProjectiveExpressions

/-- Classify a spatial cell as active from positivity of both unclamped factors. -/
def retained (v : Values Jet) : Bool := v.G.v.positiveCheck && v.D.v.positiveCheck

end BlaschkeLebesgue.Certificates.ProjectiveCell

namespace BlaschkeLebesgue.Certificates.ProjectivePointIntegral

open FixedPoint

/-- Enclose the i-th endpoint of the uniform subdivision of the unit interval. -/
def point (p n i : ℕ) : Interval := Interval.rational p (i : ℤ) (n : ℤ)
/-- Outward enclosure of an entire spatial grid interval. -/
def span (p n i : ℕ) : Interval := Interval.span (point p n i) (point p n (i + 1))
/-- Outward enclosure of a grid interval's midpoint. -/
def midpoint (p n i : ℕ) : Interval := Interval.rational p (2 * (i : ℤ) + 1) (2 * (n : ℤ))
/-- Enclosure of the half-width of a uniform grid cell. -/
def halfWidth (p n : ℕ) : Interval := Interval.rational p 1 (2 * (n : ℤ))
/-- Enclosure of the area of a uniform square grid cell. -/
def area (p n : ℕ) : Interval := Interval.rational p 1 ((n : ℤ) * n)

end BlaschkeLebesgue.Certificates.ProjectivePointIntegral
