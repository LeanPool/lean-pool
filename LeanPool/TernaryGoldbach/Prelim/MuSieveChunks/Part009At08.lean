/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 9 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `7492341` to `7574261`. -/
def windows9Part8 : List (ℕ × ℕ) :=
  [(4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096,
  65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65),
  (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65)]

theorem witness9Part8 : walkM windows9Part8 7492341 (-118) = some (7574261, -137) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `7574261` to `7655882`. -/
def windows9Part9 : List (ℕ × ℕ) :=
  [(4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096,
  65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4020, 65), (3959, 65), (4013, 65),
  (4093, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65)]

theorem witness9Part9 : walkM windows9Part9 7574261 (-137) = some (7655882, -228) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
