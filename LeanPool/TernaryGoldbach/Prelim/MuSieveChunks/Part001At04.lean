/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 1 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `2766094` to `2817514`. -/
def windows1Part4 : List (ℕ × ℕ) :=
  [(2666, 59), (2596, 59), (2566, 59), (2571, 59), (2572, 59), (2547, 59), (2566, 59), (2715,
  59), (2797, 59), (2736, 59), (2603, 59), (2384, 59), (2157, 59), (2118, 59), (2266, 59),
  (2446, 59), (2584, 59), (2688, 59), (2849, 59), (2993, 59)]

theorem witness1Part4 : walkM windows1Part4 2766094 130 = some (2817514, 30) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `2817514` to `2870152`. -/
def windows1Part5 : List (ℕ × ℕ) :=
  [(3087, 59), (3133, 59), (3108, 59), (3100, 59), (2954, 59), (2800, 59), (2612, 59), (2600,
  59), (2564, 59), (2360, 59), (2214, 59), (2227, 59), (2344, 59), (2423, 59), (2386, 59),
  (2420, 59), (2482, 59), (2572, 59), (2618, 59), (2634, 59)]

theorem witness1Part5 : walkM windows1Part5 2817514 30 = some (2870152, -147) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
