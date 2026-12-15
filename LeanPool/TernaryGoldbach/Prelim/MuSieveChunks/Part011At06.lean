/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 11 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `8913189` to `8993117`. -/
def windows11Part6 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (3883, 66), (3765, 66), (3752, 66), (3804, 66), (3879,
  66), (3888, 66), (3888, 66), (3917, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66),
  (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66)]

theorem witness11Part6 : walkM windows11Part6 8913189 (-360) = some (8993117, -434) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `8993117` to `9075037`. -/
def windows11Part7 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096,
  66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66),
  (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66)]

theorem witness11Part7 : walkM windows11Part7 8993117 (-434) = some (9075037, -382) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
