/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 4 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `4451640` to `4514884`. -/
def windows4Part6 : List (ℕ × ℕ) :=
  [(3300, 62), (3286, 62), (3254, 62), (3165, 62), (3093, 62), (3060, 62), (3084, 62), (3052,
  62), (3082, 62), (3065, 62), (3027, 62), (3052, 62), (3005, 62), (3111, 62), (3237, 62),
  (3324, 62), (3327, 62), (3324, 62), (3250, 62), (3146, 62)]

theorem witness4Part6 : walkM windows4Part6 4451640 190 = some (4514884, 274) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `4514884` to `4565880`. -/
def windows4Part7 : List (ℕ × ℕ) :=
  [(3130, 62), (3115, 62), (3016, 62), (2956, 62), (2811, 62), (2732, 62), (2670, 62), (2555,
  62), (2488, 62), (2439, 62), (2344, 62), (2322, 62), (2140, 62), (2015, 62), (2188, 62),
  (2305, 62), (2355, 62), (2364, 62), (2408, 62), (2643, 62)]

theorem witness4Part7 : walkM windows4Part7 4514884 274 = some (4565880, 366) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
