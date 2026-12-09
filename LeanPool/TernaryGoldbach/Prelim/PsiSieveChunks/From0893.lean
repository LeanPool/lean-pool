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

/-- Prime counts and logarithm checkpoints from `215723882` through `216130323`. -/
def gs893 : List (ℕ × ℕ × ℕ) := [(12685, 19189568622, 19189568627), (12570, 0, 0), (12954, 0, 0),
  (12474, 0, 0), (12628, 0, 0), (11898, 0, 0), (11956, 0, 0), (11534, 0, 0), (11630, 0, 0), (12167,
  0, 0), (11745, 0, 0), (12149, 0, 0), (12205, 0, 0), (12264, 0, 0), (12455, 0, 0), (11976, 0, 0),
  (11687, 0, 0), (12053, 0, 0), (11515, 0, 0), (11496, 0, 0), (11688, 0, 0), (11995, 0, 0), (12340,
  0, 0), (12360, 0, 0), (12551, 0, 0), (12782, 0, 0), (12897, 0, 0), (13147, 0, 0), (12744, 0, 0),
  (12609, 0, 0), (12782, 0, 0), (13550, 0, 0), (12955, 0, 0)]

theorem chunk893 : resEqT (outerT3 2 1 1 10 215723882 215707192586176210 215708489307728665
  19189509749 19189509897 gs893)
    216130323 216113569009121195 216114866941609865 19191392062 19191392200 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
