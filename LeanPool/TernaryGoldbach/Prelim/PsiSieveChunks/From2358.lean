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

/-- Prime counts and logarithm checkpoints from `812108710` through `812512786`. -/
def gs2358 : List (ℕ × ℕ × ℕ) := [(27552, 20515178692, 20515178697), (27456, 0, 0), (27900, 0, 0),
  (27324, 0, 0), (27600, 0, 0), (27156, 0, 0), (27200, 0, 0), (27270, 0, 0), (26524, 0, 0), (25998,
  0, 0), (26418, 0, 0), (25938, 0, 0), (26234, 0, 0), (26542, 0, 0), (26964, 0, 0)]

theorem chunk2358 : resEqT (outerT3 2 1 1 10 812108710 812081222709472362 812083659692018311
  20515144752 20515144787 gs2358)
    812512786 812486216754100271 812488654391977744 20515642192 20515642227 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
