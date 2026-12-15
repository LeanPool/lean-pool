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

/-- Window widths and logarithmic thresholds from `12630770` to `12712093`. -/
def windows16Part6 : List (ℕ × ℕ) :=
  [(4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096,
  68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68),
  (4096, 68), (4096, 68), (4038, 68), (3925, 68), (3728, 68)]

theorem witness16Part6 : walkM windows16Part6 12630770 (-702) = some (12712093, -935) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `12712093` to `12776761`. -/
def windows16Part7 : List (ℕ × ℕ) :=
  [(3699, 68), (3661, 68), (3623, 68), (3593, 68), (3604, 68), (3533, 68), (3255, 68), (3093,
  68), (3090, 68), (3045, 68), (3003, 68), (3072, 68), (3024, 68), (2905, 68), (2835, 68),
  (2924, 68), (3150, 68), (3215, 68), (3212, 68), (3132, 68)]

theorem witness16Part7 : walkM windows16Part7 12712093 (-935) = some (12776761, -1122) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
