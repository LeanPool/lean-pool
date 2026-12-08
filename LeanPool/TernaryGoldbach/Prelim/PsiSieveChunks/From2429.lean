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

/-- Prime counts and logarithm checkpoints from `841578838` through `842002390`. -/
def gs2429 : List (ℕ × ℕ × ℕ) := [(27944, 20550823456, 20550823461), (27700, 0, 0), (27414, 0, 0),
  (27180, 0, 0), (26960, 0, 0), (26512, 0, 0), (27608, 0, 0), (26640, 0, 0), (26340, 0, 0), (25824,
  0, 0), (25620, 0, 0), (24718, 0, 0), (25128, 0, 0), (25182, 0, 0), (26198, 0, 0), (26584, 0, 0)]

theorem chunk2429 : resEqT (outerT3 2 1 1 10 841578838 841551325492536187 841553809298911530
  20550790239 20550790272 gs2429)
    842002390 841976217939933004 841978702397635204 20551293394 20551293429 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
