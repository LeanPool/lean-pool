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

/-- Prime counts and logarithm checkpoints from `815429325` through `815838480`. -/
def gs2366 : List (ℕ × ℕ × ℕ) := [(28133, 20519259809, 20519259814), (28892, 0, 0), (28340, 0, 0),
  (28188, 0, 0), (28344, 0, 0), (28236, 0, 0), (27592, 0, 0), (26292, 0, 0), (26954, 0, 0), (26586,
  0, 0), (26830, 0, 0), (26840, 0, 0), (26098, 0, 0), (26082, 0, 0), (25748, 0, 0)]

theorem chunk2366 : resEqT (outerT3 2 1 1 10 815429325 815400346744533213 815402789233329264
  20519225293 20519225329 gs2366)
    815838480 815813136706987112 815815579869722202 20519726935 20519726969 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
