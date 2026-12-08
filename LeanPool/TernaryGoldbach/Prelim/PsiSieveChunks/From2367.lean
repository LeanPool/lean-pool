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

/-- Prime counts and logarithm checkpoints from `815838480` through `816249658`. -/
def gs2367 : List (ℕ × ℕ × ℕ) := [(25342, 20519758012, 20519758017), (25404, 0, 0), (25904, 0, 0),
  (25768, 0, 0), (25794, 0, 0), (25866, 0, 0), (25862, 0, 0), (25692, 0, 0), (26068, 0, 0), (26220,
  0, 0), (26142, 0, 0), (25514, 0, 0), (25722, 0, 0), (25272, 0, 0), (25450, 0, 0), (25158, 0, 0)]

theorem chunk2367 : resEqT (outerT3 2 1 1 10 815838480 815813136706987112 815815579869722202
  20519726935 20519726969 gs2367)
    816249658 816224910814142274 816227354609256853 20520230802 20520230836 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
