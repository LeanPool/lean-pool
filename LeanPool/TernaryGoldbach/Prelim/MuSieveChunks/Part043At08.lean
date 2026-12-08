/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 43 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `34607513` to `34689433`. -/
def windows43Part8 : List (ℕ × ℕ) :=
  [(4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096,
  74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74),
  (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74)]

theorem witness43Part8 : walkM windows43Part8 34607513 693 = some (34689433, 1279) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `34689433` to `34771353`. -/
def windows43Part9 : List (ℕ × ℕ) :=
  [(4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096,
  74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74),
  (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74)]

theorem witness43Part9 : walkM windows43Part9 34689433 1279 = some (34771353, 1533) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
