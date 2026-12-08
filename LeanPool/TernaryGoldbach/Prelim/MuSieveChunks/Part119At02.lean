/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 119 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `96331076` to `96412996`. -/
def windows119Part2 : List (ℕ × ℕ) :=
  [(4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096,
  80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80),
  (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80)]

theorem witness119Part2 : walkM windows119Part2 96331076 1266 = some (96412996, 1245) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `96412996` to `96494916`. -/
def windows119Part3 : List (ℕ × ℕ) :=
  [(4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096,
  80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80),
  (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80)]

theorem witness119Part3 : walkM windows119Part3 96412996 1245 = some (96494916, 939) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
