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

/-- Prime counts and logarithm checkpoints from `955512792` through `955917017`. -/
def gs2706 : List (ℕ × ℕ × ℕ) := [(23739, 20677783551, 20677783556), (23387, 0, 0), (23904, 0, 0),
  (23677, 0, 0), (23780, 0, 0), (23160, 0, 0), (22581, 0, 0), (22664, 0, 0), (22209, 0, 0), (22167,
  0, 0), (21754, 0, 0), (21155, 0, 0), (21319, 0, 0), (22085, 0, 0), (21837, 0, 0), (21837, 0, 0),
  (21651, 0, 0), (21319, 0, 0)]

theorem chunk2706 : resEqT (outerT3 2 1 1 10 955512792 955474708517413089 955477336113063058
  20677758693 20677758724 gs2706)
    955917017 955876377860773409 955879005913909980 20678181649 20678181682 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
