/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChecker

/-!
# Kernel replay of a segment of the prime-counting sieve
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

/-- Prime counts and logarithm checkpoints from `765544445` through `765949577`. -/
def gs2244 : List (ℕ × ℕ × ℕ) := [(9594, 20456110361, 20456110366), (9779, 0, 0), (9533, 0, 0),
  (9655, 0, 0), (9819, 0, 0), (9697, 0, 0), (10413, 0, 0), (10576, 0, 0), (9819, 0, 0), (10679, 0,
  0), (10515, 0, 0), (10453, 0, 0), (10331, 0, 0), (9778, 0, 0), (10086, 0, 0), (9737, 0, 0), (9942,
  0, 0), (10106, 0, 0), (10024, 0, 0), (9635, 0, 0), (9697, 0, 0), (10085, 0, 0), (10270, 0, 0),
  (9881, 0, 0), (10269, 0, 0), (10535, 0, 0), (10106, 0, 0), (10249, 0, 0), (10515, 0, 0), (9983, 0,
  0), (10290, 0, 0), (10311, 0, 0), (10085, 0, 0), (10168, 0, 0), (10555, 0, 0), (10086, 0, 0),
  (10310, 0, 0), (10393, 0, 0), (10576, 0, 0), (10597, 0, 0)]

theorem chunk2244 : resEqT (outerT3 2 1 1 10 765544445 765498702826861707 765501080983201266
  20456097807 20456097856 gs2244)
    765949577 765904188701325259 765906567120520760 20456626873 20456626927 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
