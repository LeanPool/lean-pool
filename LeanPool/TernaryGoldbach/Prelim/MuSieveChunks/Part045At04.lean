/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 45 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `35892901` to `35971785`. -/
def windows45Part4 : List (ℕ × ℕ) :=
  [(4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096,
  74), (4096, 74), (4096, 74), (4096, 74), (4033, 74), (3915, 74), (3917, 74), (3900, 74),
  (3784, 74), (3600, 74), (3603, 74), (3537, 74), (3539, 74)]

theorem witness45Part4 : walkM windows45Part4 35892901 2048 = some (35971785, 2346) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `35971785` to `36047828`. -/
def windows45Part5 : List (ℕ × ℕ) :=
  [(3601, 74), (3614, 74), (3445, 74), (3324, 74), (3307, 74), (3441, 74), (3563, 74), (3696,
  74), (3716, 74), (3609, 74), (3863, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74),
  (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74)]

theorem witness45Part5 : walkM windows45Part5 35971785 2346 = some (36047828, 1995) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
