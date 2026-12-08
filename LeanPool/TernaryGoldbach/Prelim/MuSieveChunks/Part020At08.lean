/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 20 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `15941853` to `16023773`. -/
def windows20Part8 : List (ℕ × ℕ) :=
  [(4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096,
  69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69),
  (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69)]

theorem witness20Part8 : walkM windows20Part8 15941853 685 = some (16023773, 903) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `16023773` to `16105693`. -/
def windows20Part9 : List (ℕ × ℕ) :=
  [(4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096,
  69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69),
  (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69)]

theorem witness20Part9 : walkM windows20Part9 16023773 903 = some (16105693, 838) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
