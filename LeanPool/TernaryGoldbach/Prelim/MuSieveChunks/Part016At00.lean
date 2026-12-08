/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 16 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `12184696` to `12266524`. -/
def windows16Part0 : List (ℕ × ℕ) :=
  [(4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4004,
  68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68),
  (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68)]

theorem witness16Part0 : walkM windows16Part0 12184696 (-646) = some (12266524, -475) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `12266524` to `12348444`. -/
def windows16Part1 : List (ℕ × ℕ) :=
  [(4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096,
  68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68),
  (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68)]

theorem witness16Part1 : walkM windows16Part1 12266524 (-475) = some (12348444, -626) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
