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

/-- Window widths and logarithmic thresholds from `30802002` to `30853216`. -/
def windows39Part0 : List (ℕ × ℕ) :=
  [(2543, 73), (2631, 73), (2582, 73), (2396, 73), (2308, 73), (2415, 73), (2491, 73), (2593,
  73), (2617, 73), (2511, 73), (2467, 73), (2421, 73), (2504, 73), (2655, 73), (2637, 73),
  (2559, 73), (2577, 73), (2769, 73), (2838, 73), (2700, 73)]

theorem witness39Part0 : walkM windows39Part0 30802002 (-2407) = some (30853216, -2383) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `30853216` to `30902685`. -/
def windows39Part1 : List (ℕ × ℕ) :=
  [(2578, 73), (2516, 73), (2495, 73), (2571, 73), (2612, 73), (2582, 73), (2602, 73), (2664,
  73), (2585, 73), (2477, 73), (2386, 73), (2286, 73), (2230, 73), (2294, 73), (2402, 73),
  (2464, 73), (2472, 73), (2457, 73), (2439, 73), (2357, 73)]

theorem witness39Part1 : walkM windows39Part1 30853216 (-2383) = some (30902685, -2477) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
