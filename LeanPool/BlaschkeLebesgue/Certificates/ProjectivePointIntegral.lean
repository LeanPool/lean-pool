/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.FixedInterval
public import LeanPool.BlaschkeLebesgue.Certificates.ProjectiveComputation
public import LeanPool.BlaschkeLebesgue.UniformGridIntegral

/-! Outward fixed-point enclosures for uniform quadrature cells. -/

@[expose] public section

open Set

namespace BlaschkeLebesgue.Certificates.ProjectivePointIntegral

open FixedPoint

theorem point_contains (p n i : ℕ) : (point p n i).Contains p (UniformGrid.point n i) := by
  simpa only [point, UniformGrid.point, Int.cast_natCast] using Interval.contains_rational p (i :
      ℤ) (n : ℤ)

theorem span_contains {p n i : ℕ} {x : ℝ}
    (hx : x ∈ Icc (UniformGrid.point n i) (UniformGrid.point n (i + 1))) : (span p n i).Contains p
      x :=
  Interval.contains_span (point_contains p n i) (point_contains p n (i + 1)) hx.1 hx.2

theorem midpoint_contains (p n i : ℕ) : (midpoint p n i).Contains p (UniformGrid.midpoint n i) := by
  simpa only [midpoint, UniformGrid.midpoint, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
    using Interval.contains_rational p (2 * (i : ℤ) + 1) (2 * (n : ℤ))

theorem halfWidth_contains (p n : ℕ) : (halfWidth p n).Contains p (UniformGrid.halfWidth n) := by
  simpa only [halfWidth, UniformGrid.halfWidth, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_one]
    using Interval.contains_rational p 1 (2 * (n : ℤ))

theorem area_contains (p n : ℕ) : (area p n).Contains p (4 * UniformGrid.halfWidth n *
    UniformGrid.halfWidth n) := by
  rw [← UniformGrid.area_eq_four_halfWidth_sq]
  simpa only [area, UniformGrid.area, Int.cast_mul, Int.cast_natCast, Int.cast_one, pow_two]
    using Interval.contains_rational p 1 ((n : ℤ) * n)

end BlaschkeLebesgue.Certificates.ProjectivePointIntegral
