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

/-- Prime counts and logarithm checkpoints from `906088867` through `906489353`. -/
def gs2586 : List (ℕ × ℕ × ℕ) := [(13963, 20624663354, 20624663359), (14273, 0, 0), (14211, 0, 0),
  (13860, 0, 0), (14170, 0, 0), (13716, 0, 0), (13736, 0, 0), (13077, 0, 0), (13035, 0, 0), (13180,
  0, 0), (13138, 0, 0), (13407, 0, 0), (13324, 0, 0), (13117, 0, 0), (12706, 0, 0), (12437, 0, 0),
  (12912, 0, 0), (12787, 0, 0), (12582, 0, 0), (11922, 0, 0), (12416, 0, 0), (12211, 0, 0), (12293,
  0, 0), (11653, 0, 0), (11159, 0, 0), (12004, 0, 0), (12375, 0, 0), (12767, 0, 0), (12809, 0, 0),
  (12582, 0, 0), (12664, 0, 0)]

theorem chunk2586 : resEqT (outerT3 2 1 1 10 906088867 906042628107714072 906045195301650374
  20624647925 20624647969 gs2586)
    906489353 906442420442361113 906444987913833422 20625089824 20625089862 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
