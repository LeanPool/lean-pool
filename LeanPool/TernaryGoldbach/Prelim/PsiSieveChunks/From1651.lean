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

/-- Prime counts and logarithm checkpoints from `522285959` through `522658389`. -/
def gs1651 : List (ℕ × ℕ × ℕ) := [(8813, 20073742681, 20073742686), (8993, 0, 0), (9355, 0, 0),
  (8752, 0, 0), (8974, 0, 0), (8752, 0, 0), (8954, 0, 0), (9154, 0, 0), (8893, 0, 0), (8752, 0, 0),
  (8532, 0, 0), (8251, 0, 0), (8110, 0, 0), (7990, 0, 0), (8512, 0, 0), (8953, 0, 0), (8833, 0, 0),
  (8733, 0, 0), (8471, 0, 0), (8432, 0, 0), (8471, 0, 0), (8713, 0, 0), (9094, 0, 0), (9314, 0, 0),
  (9616, 0, 0), (9476, 0, 0), (10479, 0, 0), (10740, 0, 0), (10018, 0, 0), (10298, 0, 0), (10439, 0,
  0), (10319, 0, 0), (10278, 0, 0), (10158, 0, 0), (10259, 0, 0), (10459, 0, 0), (10399, 0, 0),
  (9596, 0, 0), (9977, 0, 0), (10118, 0, 0)]

theorem chunk1651 : resEqT (outerT3 2 1 1 10 522285959 522249065073830909 522251054344916028
  20073725783 20073725836 gs1651)
    522658389 522622583354563699 522624572959904519 20074438602 20074438658 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
