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

/-- Window widths and logarithmic thresholds from `12479754` to `12550329`. -/
def windows16Part4 : List (ℕ × ℕ) :=
  [(3347, 68), (3285, 68), (3267, 68), (3211, 68), (3256, 68), (3326, 68), (3310, 68), (3333,
  68), (3555, 68), (3753, 68), (3741, 68), (3631, 68), (3476, 68), (3477, 68), (3550, 68),
  (3638, 68), (3863, 68), (3883, 68), (3813, 68), (3860, 68)]

theorem witness16Part4 : walkM windows16Part4 12479754 (-984) = some (12550329, -848) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `12550329` to `12630770`. -/
def windows16Part5 : List (ℕ × ℕ) :=
  [(3733, 68), (3622, 68), (3680, 68), (3921, 68), (4096, 68), (4096, 68), (4096, 68), (4096,
  68), (4096, 68), (4045, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68),
  (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68)]

theorem witness16Part5 : walkM windows16Part5 12550329 (-848) = some (12630770, -702) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
