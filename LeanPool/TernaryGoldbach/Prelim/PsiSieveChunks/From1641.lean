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

/-- Prime counts and logarithm checkpoints from `518213742` through `518620603`. -/
def gs1641 : List (ℕ × ℕ × ℕ) := [(12441, 20065922349, 20065922354), (12582, 0, 0), (12803, 0, 0),
  (12823, 0, 0), (13244, 0, 0), (12943, 0, 0), (12522, 0, 0), (12562, 0, 0), (12441, 0, 0), (12442,
  0, 0), (12622, 0, 0), (12341, 0, 0), (12562, 0, 0), (12743, 0, 0), (12842, 0, 0), (12663, 0, 0),
  (13144, 0, 0), (13184, 0, 0), (13264, 0, 0), (13746, 0, 0), (12863, 0, 0), (12984, 0, 0), (12923,
  0, 0), (12763, 0, 0), (12964, 0, 0), (12722, 0, 0), (12482, 0, 0), (12302, 0, 0), (12201, 0, 0),
  (12421, 0, 0), (12663, 0, 0), (11659, 0, 0)]

theorem chunk1641 : resEqT (outerT3 2 1 1 10 518213742 518180655349325863 518182639804967994
  20065898320 20065898371 gs1641)
    518620603 518586957335429743 518588942288525225 20066683132 20066683185 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
