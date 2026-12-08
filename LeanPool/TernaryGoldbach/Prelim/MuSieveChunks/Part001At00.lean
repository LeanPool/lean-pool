/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 1 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `2559778` to `2604686`. -/
def windows1Part0 : List (ℕ × ℕ) :=
  [(1956, 59), (2098, 59), (2044, 59), (2029, 59), (2093, 59), (2024, 59), (2056, 59), (2195,
  59), (2303, 59), (2349, 59), (2296, 59), (2249, 59), (2230, 59), (2273, 59), (2436, 59),
  (2432, 59), (2444, 59), (2483, 59), (2484, 59), (2434, 59)]

theorem witness1Part0 : walkM windows1Part0 2559778 358 = some (2604686, 176) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `2604686` to `2652610`. -/
def windows1Part1 : List (ℕ × ℕ) :=
  [(2366, 59), (2284, 59), (2264, 59), (2334, 59), (2516, 59), (2590, 59), (2498, 59), (2442,
  59), (2430, 59), (2307, 59), (2248, 59), (2319, 59), (2317, 59), (2308, 59), (2331, 59),
  (2400, 59), (2429, 59), (2435, 59), (2526, 59), (2580, 59)]

theorem witness1Part1 : walkM windows1Part1 2604686 176 = some (2652610, 136) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
