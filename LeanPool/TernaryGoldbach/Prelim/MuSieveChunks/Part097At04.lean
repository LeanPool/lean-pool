/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 97 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `78472516` to `78554436`. -/
def windows97Part4 : List (ℕ × ℕ) :=
  [(4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096,
  78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78),
  (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78)]

theorem witness97Part4 : walkM windows97Part4 78472516 18 = some (78554436, -114) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `78554436` to `78636356`. -/
def windows97Part5 : List (ℕ × ℕ) :=
  [(4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096,
  78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78),
  (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78)]

theorem witness97Part5 : walkM windows97Part5 78554436 (-114) = some (78636356, -15) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
