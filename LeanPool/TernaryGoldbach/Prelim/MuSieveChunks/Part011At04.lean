/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 11 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `8777238` to `8835980`. -/
def windows11Part4 : List (ℕ × ℕ) :=
  [(3367, 66), (3287, 66), (3097, 66), (2947, 66), (2884, 66), (2782, 66), (2684, 66), (2595,
  66), (2479, 66), (2508, 66), (2652, 66), (2797, 66), (2909, 66), (2872, 66), (2907, 66),
  (3083, 66), (3133, 66), (3171, 66), (3254, 66), (3334, 66)]

theorem witness11Part4 : walkM windows11Part4 8777238 (-681) = some (8835980, -671) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `8835980` to `8913189`. -/
def windows11Part5 : List (ℕ × ℕ) :=
  [(3424, 66), (3388, 66), (3405, 66), (3432, 66), (3381, 66), (3626, 66), (3916, 66), (3964,
  66), (3994, 66), (4044, 66), (4052, 66), (3976, 66), (3971, 66), (4060, 66), (4096, 66),
  (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66)]

theorem witness11Part5 : walkM windows11Part5 8835980 (-671) = some (8913189, -360) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
