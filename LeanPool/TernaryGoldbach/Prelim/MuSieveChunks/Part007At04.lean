/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 7 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `6076878` to `6156481`. -/
def windows7Part4 : List (ℕ × ℕ) :=
  [(4014, 64), (3950, 64), (3794, 64), (3696, 64), (3752, 64), (3704, 64), (3752, 64), (3900,
  64), (4037, 64), (4096, 64), (4096, 64), (4096, 64), (4096, 64), (4096, 64), (4096, 64),
  (4096, 64), (4096, 64), (4096, 64), (4088, 64), (4052, 64)]

theorem witness7Part4 : walkM windows7Part4 6076878 188 = some (6156481, 204) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `6156481` to `6235002`. -/
def windows7Part5 : List (ℕ × ℕ) :=
  [(3927, 64), (3822, 64), (3836, 64), (3987, 64), (4096, 64), (4096, 64), (4096, 64), (4016,
  64), (3933, 64), (3890, 64), (3950, 64), (4096, 64), (4096, 64), (4011, 64), (3909, 64),
  (3767, 64), (3716, 64), (3777, 64), (3779, 64), (3721, 64)]

theorem witness7Part5 : walkM windows7Part5 6156481 204 = some (6235002, 286) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
