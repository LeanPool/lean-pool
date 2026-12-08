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

/-- Prime counts and logarithm checkpoints from `965917057` through `966336701`. -/
def gs2731 : List (ℕ × ℕ × ℕ) := [(29255, 20688618810, 20688618815), (28861, 0, 0), (28717, 0, 0),
  (28510, 0, 0), (28013, 0, 0), (28428, 0, 0), (28117, 0, 0), (27227, 0, 0), (26607, 0, 0), (26399,
  0, 0), (27517, 0, 0), (27828, 0, 0), (28158, 0, 0), (27849, 0, 0), (28158, 0, 0)]

theorem chunk2731 : resEqT (outerT3 2 1 1 10 965917057 965884154059548831 965886795850096255
  20688588512 20688588542 gs2731)
    966336701 966302812455708069 966305454832881895 20689022866 20689022896 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
