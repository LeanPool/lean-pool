/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 44 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `35402980` to `35483385`. -/
def windows44Part8 : List (ℕ × ℕ) :=
  [(3824, 74), (3793, 74), (3749, 74), (3919, 74), (4055, 74), (4065, 74), (4075, 74), (4096,
  74), (4096, 74), (4096, 74), (4090, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74),
  (4096, 74), (4096, 74), (4096, 74), (3940, 74), (3935, 74)]

theorem witness44Part8 : walkM windows44Part8 35402980 2261 = some (35483385, 2181) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `35483385` to `35565272`. -/
def windows44Part9 : List (ℕ × ℕ) :=
  [(4069, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096,
  74), (4096, 74), (4090, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74),
  (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74)]

theorem witness44Part9 : walkM windows44Part9 35483385 2181 = some (35565272, 2066) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
