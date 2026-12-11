/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import Mathlib.Data.Rat.Defs

/-! The completion contribution needed by the final volume bound in each radius interval. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.CompletionBudget

/-- Rational bound on the completion contribution as a function of the total deficit. -/
def average (A : ℚ) : ℚ :=
  min (427 / 200000) (133 / 2000 * A - 579 / 200000)

/-- Interpret a signed fixed-point integer as a rational number at precision `p`. -/
def dyadic (p : ℕ) (v : ℤ) : ℚ := (v : ℚ) / (2 : ℚ) ^ p

end BlaschkeLebesgue.Certificates.CompletionBudget
