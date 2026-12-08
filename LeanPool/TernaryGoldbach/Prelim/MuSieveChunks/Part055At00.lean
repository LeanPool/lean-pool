/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 55 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `43738436` to `43820356`. -/
def windows55Part0 : List (ℕ × ℕ) :=
  [(4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096,
  75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75),
  (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75)]

theorem witness55Part0 : walkM windows55Part0 43738436 487 = some (43820356, 887) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `43820356` to `43902276`. -/
def windows55Part1 : List (ℕ × ℕ) :=
  [(4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096,
  75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75),
  (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75)]

theorem witness55Part1 : walkM windows55Part1 43820356 887 = some (43902276, 913) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
