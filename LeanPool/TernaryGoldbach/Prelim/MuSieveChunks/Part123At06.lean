/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 123 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `99935556` to `100001092`. -/
def windows123Part6 : List (ℕ × ℕ) :=
  [(4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096,
  80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80),
  (4096, 80)]

theorem witness123Part6 : walkM windows123Part6 99935556 2014 = some (100001092, 1951) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
