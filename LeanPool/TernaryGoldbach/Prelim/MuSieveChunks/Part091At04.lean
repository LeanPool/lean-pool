/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 91 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `73557316` to `73639236`. -/
def windows91Part4 : List (ℕ × ℕ) :=
  [(4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096,
  78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78),
  (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78)]

theorem witness91Part4 : walkM windows91Part4 73557316 (-2576) = some (73639236, -2315) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `73639236` to `73721156`. -/
def windows91Part5 : List (ℕ × ℕ) :=
  [(4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096,
  78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78),
  (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78)]

theorem witness91Part5 : walkM windows91Part5 73639236 (-2315) = some (73721156, -2732) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
