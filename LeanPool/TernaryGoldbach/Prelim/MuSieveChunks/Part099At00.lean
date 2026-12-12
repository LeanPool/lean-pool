/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 99 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `79783236` to `79865156`. -/
def windows99Part0 : List (ℕ × ℕ) :=
  [(4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 79), (4096,
  79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79),
  (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79)]

theorem witness99Part0 : walkM windows99Part0 79783236 784 = some (79865156, 857) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `79865156` to `79947076`. -/
def windows99Part1 : List (ℕ × ℕ) :=
  [(4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096,
  79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79),
  (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79)]

theorem witness99Part1 : walkM windows99Part1 79865156 857 = some (79947076, 915) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
