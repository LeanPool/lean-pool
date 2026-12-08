/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 39 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `31003445` to `31084953`. -/
def windows39Part4 : List (ℕ × ℕ) :=
  [(3800, 73), (3980, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096,
  73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73),
  (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73)]

theorem witness39Part4 : walkM windows39Part4 31003445 (-2046) = some (31084953, -1662) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `31084953` to `31166873`. -/
def windows39Part5 : List (ℕ × ℕ) :=
  [(4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096,
  73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73),
  (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73)]

theorem witness39Part5 : walkM windows39Part5 31084953 (-1662) = some (31166873, -1495) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
