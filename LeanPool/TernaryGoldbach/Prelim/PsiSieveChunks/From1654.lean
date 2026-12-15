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

/-- Prime counts and logarithm checkpoints from `523462334` through `523867432`. -/
def gs1654 : List (ℕ × ℕ × ℕ) := [(14054, 20076002481, 20076002486), (13954, 0, 0), (14334, 0, 0),
  (14094, 0, 0), (13071, 0, 0), (12929, 0, 0), (13110, 0, 0), (13452, 0, 0), (13130, 0, 0), (12569,
  0, 0), (13090, 0, 0), (13411, 0, 0), (13573, 0, 0), (13351, 0, 0), (12889, 0, 0), (12488, 0, 0),
  (12569, 0, 0), (11986, 0, 0), (11886, 0, 0), (11584, 0, 0), (11565, 0, 0), (11444, 0, 0), (11926,
  0, 0), (11705, 0, 0), (11605, 0, 0), (11745, 0, 0), (11163, 0, 0), (10581, 0, 0), (10179, 0, 0),
  (10019, 0, 0), (10420, 0, 0), (10380, 0, 0), (10842, 0, 0)]

theorem chunk1654 : resEqT (outerT3 2 1 1 10 523462334 523430630062236224 523432620589680976
  20075975609 20075975661 gs1654)
    523867432 523832839681210788 523834830683184468 20076749192 20076749245 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
