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

/-- Window widths and logarithmic thresholds from `6381894` to `6431464`. -/
def windows7Part8 : List (ℕ × ℕ) :=
  [(3210, 64), (3044, 64), (2808, 64), (2712, 64), (2673, 64), (2596, 64), (2453, 64), (2432,
  64), (2455, 64), (2403, 64), (2410, 64), (2415, 64), (2376, 64), (2380, 64), (2357, 64),
  (2271, 64), (2245, 64), (2210, 64), (2096, 64), (2024, 64)]

theorem witness7Part8 : walkM windows7Part8 6381894 475 = some (6431464, 834) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `6431464` to `6466754`. -/
def windows7Part9 : List (ℕ × ℕ) :=
  [(1937, 64), (1809, 64), (1676, 64), (1643, 64), (1677, 64), (1746, 64), (1740, 64), (1665,
  64), (1611, 64), (1544, 64), (1629, 64), (1863, 64), (1928, 64), (1844, 64), (1770, 64),
  (1779, 64), (1895, 64), (1944, 64), (1856, 64), (1734, 64)]

theorem witness7Part9 : walkM windows7Part9 6431464 834 = some (6466754, 931) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
