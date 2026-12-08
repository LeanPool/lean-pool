/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 25 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `19874013` to `19955933`. -/
def windows25Part6 : List (ℕ × ℕ) :=
  [(4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096,
  70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70),
  (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 71)]

theorem witness25Part6 : walkM windows25Part6 19874013 (-521) = some (19955933, -784) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `19955933` to `20037853`. -/
def windows25Part7 : List (ℕ × ℕ) :=
  [(4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096,
  71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71),
  (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71)]

theorem witness25Part7 : walkM windows25Part7 19955933 (-784) = some (20037853, -1223) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
