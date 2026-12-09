/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 10 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `8311242` to `8393162`. -/
def windows10Part8 : List (ℕ × ℕ) :=
  [(4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096,
  65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65),
  (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 66)]

theorem witness10Part8 : walkM windows10Part8 8311242 (-75) = some (8393162, -59) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `8393162` to `8475082`. -/
def windows10Part9 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096,
  66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66),
  (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66)]

theorem witness10Part9 : walkM windows10Part9 8393162 (-59) = some (8475082, 199) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
