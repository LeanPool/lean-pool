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

/-- Window widths and logarithmic thresholds from `96658756` to `96740676`. -/
def windows119Part6 : List (ℕ × ℕ) :=
  [(4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096,
  80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80),
  (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80)]

theorem witness119Part6 : walkM windows119Part6 96658756 1167 = some (96740676, 1149) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `96740676` to `96822596`. -/
def windows119Part7 : List (ℕ × ℕ) :=
  [(4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096,
  80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80),
  (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80)]

theorem witness119Part7 : walkM windows119Part7 96740676 1149 = some (96822596, 1160) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
