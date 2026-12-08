/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 92 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `74540356` to `74622276`. -/
def windows92Part6 : List (ℕ × ℕ) :=
  [(4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096,
  78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78),
  (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78)]

theorem witness92Part6 : walkM windows92Part6 74540356 (-2150) = some (74622276, -2185) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `74622276` to `74704196`. -/
def windows92Part7 : List (ℕ × ℕ) :=
  [(4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096,
  78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78),
  (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78)]

theorem witness92Part7 : walkM windows92Part7 74622276 (-2185) = some (74704196, -2129) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
