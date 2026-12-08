/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 5 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `4959230` to `4997398`. -/
def windows5Part4 : List (ℕ × ℕ) :=
  [(1982, 62), (1892, 62), (1776, 62), (1758, 62), (1788, 62), (1836, 62), (1955, 62), (2011,
  62), (2005, 62), (1979, 62), (1949, 62), (1973, 62), (1970, 62), (1936, 62), (1977, 62),
  (1977, 63), (1904, 63), (1842, 63), (1872, 63), (1786, 63)]

theorem witness5Part4 : walkM windows5Part4 4959230 (-669) = some (4997398, -753) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `4997398` to `5039240`. -/
def windows5Part5 : List (ℕ × ℕ) :=
  [(1747, 63), (1788, 63), (1867, 63), (2048, 63), (2134, 63), (2083, 63), (2113, 63), (2232,
  63), (2255, 63), (2219, 63), (2218, 63), (2166, 63), (2078, 63), (2075, 63), (2091, 63),
  (2080, 63), (2121, 63), (2167, 63), (2173, 63), (2187, 63)]

theorem witness5Part5 : walkM windows5Part5 4997398 (-753) = some (5039240, -613) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
