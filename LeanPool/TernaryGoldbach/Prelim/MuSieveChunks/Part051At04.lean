/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 51 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `40789316` to `40871236`. -/
def windows51Part4 : List (ℕ × ℕ) :=
  [(4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096,
  75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75),
  (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75)]

theorem witness51Part4 : walkM windows51Part4 40789316 (-1339) = some (40871236, -1379) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `40871236` to `40953156`. -/
def windows51Part5 : List (ℕ × ℕ) :=
  [(4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096,
  75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75),
  (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75)]

theorem witness51Part5 : walkM windows51Part5 40871236 (-1379) = some (40953156, -1046) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
