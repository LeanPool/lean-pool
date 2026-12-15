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

/-- Prime counts and logarithm checkpoints from `736005076` through `736417412`. -/
def gs2172 : List (ℕ × ℕ × ℕ) := [(23072, 20416778918, 20416778923), (23439, 0, 0), (23174, 0, 0),
  (23745, 0, 0), (23807, 0, 0), (23583, 0, 0), (23174, 0, 0), (22398, 0, 0), (22909, 0, 0), (23296,
  0, 0), (22562, 0, 0), (22541, 0, 0), (22317, 0, 0), (22317, 0, 0), (22827, 0, 0), (22337, 0, 0),
  (22562, 0, 0), (22276, 0, 0)]

theorem chunk2172 : resEqT (outerT3 2 1 1 10 736005076 735973889302003422 735976228790848783
  20416747556 20416747593 gs2172)
    736417412 736385435008374749 736387775125067449 20417307634 20417307672 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
