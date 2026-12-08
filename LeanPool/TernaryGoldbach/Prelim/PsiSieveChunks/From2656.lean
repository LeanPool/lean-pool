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

/-- Prime counts and logarithm checkpoints from `935023578` through `935449028`. -/
def gs2656 : List (ℕ × ℕ × ℕ) := [(23610, 20656107552, 20656107557), (23591, 0, 0), (24602, 0, 0),
  (24850, 0, 0), (24726, 0, 0), (24313, 0, 0), (24726, 0, 0), (25326, 0, 0), (24995, 0, 0), (25057,
  0, 0), (25986, 0, 0), (25470, 0, 0), (25305, 0, 0), (25698, 0, 0), (25800, 0, 0), (25512, 0, 0),
  (25883, 0, 0)]

theorem chunk2656 : resEqT (outerT3 2 1 1 10 935023578 934986032679073082 934988637876222518
  20656082287 20656082320 gs2656)
    935449028 935413803913461619 935416409665465085 20656537201 20656537232 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
