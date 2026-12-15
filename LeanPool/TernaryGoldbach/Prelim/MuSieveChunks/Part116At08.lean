/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 116 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `94364996` to `94446916`. -/
def windows116Part8 : List (ℕ × ℕ) :=
  [(4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096,
  79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79),
  (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79)]

theorem witness116Part8 : walkM windows116Part8 94364996 2488 = some (94446916, 2192) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `94446916` to `94528836`. -/
def windows116Part9 : List (ℕ × ℕ) :=
  [(4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096,
  79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79),
  (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79)]

theorem witness116Part9 : walkM windows116Part9 94446916 2192 = some (94528836, 1787) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
