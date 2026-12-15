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

/-- Prime counts and logarithm checkpoints from `202435463` through `202843793`. -/
def gs860 : List (ℕ × ℕ × ℕ) := [(11649, 19125989233, 19125989238), (11381, 0, 0), (11380, 0, 0),
  (10922, 0, 0), (10998, 0, 0), (11286, 0, 0), (10711, 0, 0), (10578, 0, 0), (10214, 0, 0), (10405,
  0, 0), (10119, 0, 0), (9812, 0, 0), (10138, 0, 0), (10234, 0, 0), (10463, 0, 0), (10635, 0, 0),
  (10845, 0, 0), (10387, 0, 0), (10482, 0, 0), (10253, 0, 0), (10578, 0, 0), (10425, 0, 0), (10559,
  0, 0), (10463, 0, 0), (10253, 0, 0), (9851, 0, 0), (10004, 0, 0), (10138, 0, 0), (9699, 0, 0),
  (9755, 0, 0), (9087, 0, 0), (8646, 0, 0), (9010, 0, 0), (8837, 0, 0), (9392, 0, 0), (9144, 0, 0),
  (9297, 0, 0), (9851, 0, 0), (10043, 0, 0), (10406, 0, 0)]

theorem chunk860 : resEqT (outerT3 2 1 1 10 202435463 202418656317146029 202419914962965594
  19125931616 19125931768 gs860)
    202843793 202825428470342218 202826688193432558 19127946674 19127946820 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
