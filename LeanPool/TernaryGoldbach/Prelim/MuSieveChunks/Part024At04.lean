/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 24 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `18890973` to `18972893`. -/
def windows24Part4 : List (ℕ × ℕ) :=
  [(4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096,
  70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70),
  (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70)]

theorem witness24Part4 : walkM windows24Part4 18890973 (-306) = some (18972893, -222) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `18972893` to `19054813`. -/
def windows24Part5 : List (ℕ × ℕ) :=
  [(4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096,
  70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70),
  (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70)]

theorem witness24Part5 : walkM windows24Part5 18972893 (-222) = some (19054813, -356) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
