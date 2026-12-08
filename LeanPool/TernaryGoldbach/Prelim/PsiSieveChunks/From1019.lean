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

/-- Prime counts and logarithm checkpoints from `265406418` through `265817602`. -/
def gs1019 : List (ℕ × ℕ × ℕ) := [(13212, 19396822638, 19396822643), (13302, 0, 0), (13078, 0, 0),
  (13236, 0, 0), (13134, 0, 0), (13082, 0, 0), (13228, 0, 0), (12890, 0, 0), (12478, 0, 0), (12428,
  0, 0), (12450, 0, 0), (12316, 0, 0), (12644, 0, 0), (12426, 0, 0), (12390, 0, 0), (12676, 0, 0),
  (12702, 0, 0), (12842, 0, 0), (11988, 0, 0), (11832, 0, 0), (11688, 0, 0), (12072, 0, 0), (12294,
  0, 0), (12226, 0, 0), (12200, 0, 0), (12540, 0, 0), (12718, 0, 0), (12372, 0, 0), (12348, 0, 0),
  (12066, 0, 0), (11666, 0, 0), (11316, 0, 0), (11344, 0, 0)]

theorem chunk1019 : resEqT (outerT3 2 1 1 10 265406418 265393038001277105 265394470679184583
  19396772802 19396772921 gs1019)
    265817602 265806438027931736 265807871708344081 19398320873 19398320977 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
