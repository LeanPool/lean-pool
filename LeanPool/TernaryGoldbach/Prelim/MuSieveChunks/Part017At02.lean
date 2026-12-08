/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 17 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `13003565` to `13079240`. -/
def windows17Part2 : List (ℕ × ℕ) :=
  [(3679, 68), (3782, 68), (3871, 68), (3775, 68), (3642, 68), (3712, 68), (3791, 68), (3808,
  68), (3763, 68), (3640, 68), (3629, 68), (3607, 68), (3558, 68), (3579, 68), (3676, 68),
  (3841, 68), (4034, 68), (4096, 68), (4096, 68), (4096, 68)]

theorem witness17Part2 : walkM windows17Part2 13003565 (-945) = some (13079240, -727) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `13079240` to `13161160`. -/
def windows17Part3 : List (ℕ × ℕ) :=
  [(4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096,
  68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68),
  (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68)]

theorem witness17Part3 : walkM windows17Part3 13079240 (-727) = some (13161160, -634) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
