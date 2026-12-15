/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 5 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `5039240` to `5084956`. -/
def windows5Part6 : List (ℕ × ℕ) :=
  [(2204, 63), (2197, 63), (2265, 63), (2464, 63), (2619, 63), (2552, 63), (2332, 63), (2232,
  63), (2227, 63), (2290, 63), (2355, 63), (2303, 63), (2192, 63), (2172, 63), (2233, 63),
  (2227, 63), (2224, 63), (2293, 63), (2185, 63), (2150, 63)]

theorem witness5Part6 : walkM windows5Part6 5039240 (-613) = some (5084956, -613) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `5084956` to `5136532`. -/
def windows5Part7 : List (ℕ × ℕ) :=
  [(2224, 63), (2236, 63), (2232, 63), (2140, 63), (2116, 63), (2148, 63), (2318, 63), (2444,
  63), (2483, 63), (2649, 63), (2812, 63), (2756, 63), (2775, 63), (2839, 63), (2860, 63),
  (2816, 63), (2874, 63), (2950, 63), (2984, 63), (2920, 63)]

theorem witness5Part7 : walkM windows5Part7 5084956 (-613) = some (5136532, -426) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
