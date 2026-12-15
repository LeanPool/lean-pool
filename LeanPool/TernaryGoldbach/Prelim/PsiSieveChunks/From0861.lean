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

/-- Prime counts and logarithm checkpoints from `202843793` through `203245891`. -/
def gs861 : List (ℕ × ℕ × ℕ) := [(10120, 19127996635, 19127996640), (9660, 0, 0), (9641, 0, 0),
  (10043, 0, 0), (10292, 0, 0), (10387, 0, 0), (10483, 0, 0), (9986, 0, 0), (9545, 0, 0), (9756, 0,
  0), (9910, 0, 0), (9622, 0, 0), (9488, 0, 0), (9125, 0, 0), (9642, 0, 0), (9335, 0, 0), (9527, 0,
  0), (9393, 0, 0), (9316, 0, 0), (9508, 0, 0), (9355, 0, 0), (9832, 0, 0), (9642, 0, 0), (10063, 0,
  0), (9928, 0, 0), (10503, 0, 0), (10770, 0, 0), (10101, 0, 0), (10197, 0, 0), (10330, 0, 0),
  (10427, 0, 0), (10369, 0, 0), (10388, 0, 0), (10770, 0, 0), (11096, 0, 0), (10790, 0, 0), (10465,
  0, 0), (10828, 0, 0), (10675, 0, 0), (10790, 0, 0)]

theorem chunk861 : resEqT (outerT3 2 1 1 10 202843793 202825428470342218 202826688193432558
  19127946674 19127946820 gs861)
    203245891 203227939071536388 203229199840070281 19129927019 19129927159 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
