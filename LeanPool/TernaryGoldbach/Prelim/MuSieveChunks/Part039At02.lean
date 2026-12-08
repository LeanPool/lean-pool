/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 39 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `30902685` to `30946668`. -/
def windows39Part2 : List (ℕ × ℕ) :=
  [(2275, 73), (2248, 73), (2152, 73), (2153, 73), (2248, 73), (2251, 73), (2141, 73), (2068,
  73), (2097, 73), (2099, 73), (2083, 73), (2122, 73), (2114, 73), (2125, 73), (2169, 73),
  (2211, 73), (2205, 73), (2327, 73), (2396, 73), (2499, 73)]

theorem witness39Part2 : walkM windows39Part2 30902685 (-2477) = some (30946668, -2382) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `30946668` to `31003445`. -/
def windows39Part3 : List (ℕ × ℕ) :=
  [(2561, 73), (2668, 73), (2912, 73), (2884, 73), (2719, 73), (2645, 73), (2493, 73), (2264,
  73), (2228, 73), (2348, 73), (2544, 73), (2695, 73), (2741, 73), (2872, 73), (3056, 73),
  (3111, 73), (3316, 73), (3468, 73), (3564, 73), (3688, 73)]

theorem witness39Part3 : walkM windows39Part3 30946668 (-2382) = some (31003445, -2046) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
