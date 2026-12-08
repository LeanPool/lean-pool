/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 21 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `16761053` to `16842973`. -/
def windows21Part8 : List (ℕ × ℕ) :=
  [(4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 70), (4096, 70), (4096, 70), (4096,
  70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70),
  (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70)]

theorem witness21Part8 : walkM windows21Part8 16761053 303 = some (16842973, 83) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `16842973` to `16924893`. -/
def windows21Part9 : List (ℕ × ℕ) :=
  [(4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096,
  70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70),
  (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70)]

theorem witness21Part9 : walkM windows21Part9 16842973 83 = some (16924893, -103) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
