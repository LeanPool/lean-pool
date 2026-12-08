/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 22 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `17580253` to `17662173`. -/
def windows22Part8 : List (ℕ × ℕ) :=
  [(4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096,
  70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70),
  (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70)]

theorem witness22Part8 : walkM windows22Part8 17580253 (-576) = some (17662173, -601) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `17662173` to `17744093`. -/
def windows22Part9 : List (ℕ × ℕ) :=
  [(4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096,
  70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70),
  (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70)]

theorem witness22Part9 : walkM windows22Part9 17662173 (-601) = some (17744093, -639) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
