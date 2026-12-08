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

/-- Prime counts and logarithm checkpoints from `776329081` through `776736496`. -/
def gs2271 : List (ℕ × ℕ × ℕ) := [(12733, 20470103461, 20470103466), (12017, 0, 0), (12425, 0, 0),
  (12979, 0, 0), (13060, 0, 0), (12549, 0, 0), (12119, 0, 0), (11811, 0, 0), (12181, 0, 0), (12077,
  0, 0), (12713, 0, 0), (12569, 0, 0), (12631, 0, 0), (12712, 0, 0), (12283, 0, 0), (12508, 0, 0),
  (12548, 0, 0), (12836, 0, 0), (12446, 0, 0), (12508, 0, 0), (12058, 0, 0), (12241, 0, 0), (11996,
  0, 0), (11792, 0, 0), (11894, 0, 0), (12200, 0, 0), (12345, 0, 0), (12221, 0, 0), (12365, 0, 0),
  (12364, 0, 0), (12303, 0, 0), (12181, 0, 0), (11750, 0, 0)]

theorem chunk2271 : resEqT (outerT3 2 1 1 10 776329081 776286089271860903 776288477146275955
  20470087040 20470087083 gs2271)
    776736496 776692589310892570 776694977501700944 20470611697 20470611746 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
