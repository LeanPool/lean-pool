/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 2 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `3313776` to `3356317`. -/
def windows2Part6 : List (ℕ × ℕ) :=
  [(1768, 60), (1781, 60), (1845, 60), (1995, 60), (1989, 60), (1907, 60), (2029, 60), (2056,
  60), (1988, 60), (2128, 60), (2310, 60), (2361, 60), (2363, 60), (2230, 60), (2104, 60),
  (2255, 60), (2317, 60), (2292, 60), (2371, 60), (2452, 60)]

theorem witness2Part6 : walkM windows2Part6 3313776 (-508) = some (3356317, -291) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `3356317` to `3404881`. -/
def windows2Part7 : List (ℕ × ℕ) :=
  [(2505, 60), (2647, 60), (2844, 60), (2756, 60), (2496, 60), (2443, 60), (2504, 60), (2468,
  60), (2376, 60), (2364, 60), (2425, 60), (2344, 60), (2189, 60), (2132, 60), (2203, 60),
  (2264, 60), (2289, 60), (2391, 60), (2481, 60), (2443, 60)]

theorem witness2Part7 : walkM windows2Part7 3356317 (-291) = some (3404881, -311) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
