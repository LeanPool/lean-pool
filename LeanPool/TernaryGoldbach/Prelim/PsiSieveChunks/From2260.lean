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

/-- Prime counts and logarithm checkpoints from `771851011` through `772255814`. -/
def gs2260 : List (ℕ × ℕ × ℕ) := [(16905, 20464323998, 20464324003), (15778, 0, 0), (15349, 0, 0),
  (16106, 0, 0), (16147, 0, 0), (16433, 0, 0), (16475, 0, 0), (16515, 0, 0), (16782, 0, 0), (17047,
  0, 0), (17580, 0, 0), (17293, 0, 0), (16577, 0, 0), (16986, 0, 0), (17334, 0, 0), (17048, 0, 0),
  (17273, 0, 0), (17497, 0, 0), (17191, 0, 0), (17478, 0, 0), (17457, 0, 0), (17089, 0, 0), (16945,
  0, 0), (17518, 0, 0)]

theorem chunk2260 : resEqT (outerT3 2 1 1 10 771851011 771812351689999154 771814734865941775
  20464302079 20464302118 gs2260)
    772255814 772217877288471354 772220260898184404 20464826399 20464826439 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
