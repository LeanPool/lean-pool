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
public import Mathlib.Data.Rat.Cast.Order

/-! Outward enclosure of rational values and the real interpretation of fixed-point endpoints. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.FixedPoint

/-- Interpret a rational as an outward rounded fixed-point interval. -/
def rational (p : ℕ) (q : ℚ) : Interval := Interval.rational p q.num q.den

/-- Convert one signed fixed-point endpoint back to its rational value. -/
def ratValue (p : ℕ) (z : ℤ) : ℚ := z / (scale p)

theorem rational_contains (p : ℕ) (q : ℚ) : (rational p q).Contains p (q : ℝ) := by
  simpa only [rational, Rat.cast_def, Int.cast_natCast] using Interval.contains_rational p q.num
      q.den

theorem ratValue_cast (p : ℕ) (z : ℤ) : (ratValue p z : ℝ) = value p z := by
  simp only [ratValue, value, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

theorem le_value {p : ℕ} {q : ℚ} {z : ℤ} (h : q ≤ ratValue p z) : (q : ℝ) ≤ value p z := by
  simpa only [ratValue_cast] using (Rat.cast_le (K := ℝ)).2 h

end BlaschkeLebesgue.Certificates.FixedPoint
