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

/-- Prime counts and logarithm checkpoints from `918866910` through `919288678`. -/
def gs2617 : List (ℕ × ℕ × ℕ) := [(26707, 20638680912, 20638680917), (26769, 0, 0), (28070, 0, 0),
  (28235, 0, 0), (28771, 0, 0), (28297, 0, 0), (27987, 0, 0), (28524, 0, 0), (28400, 0, 0), (27719,
  0, 0), (27925, 0, 0), (27636, 0, 0), (29144, 0, 0), (28709, 0, 0), (28875, 0, 0)]

theorem chunk2617 : resEqT (outerT3 2 1 1 10 918866910 918832992078451698 918835575182259012
  20638651832 20638651862 gs2617)
    919288678 919256274565638602 919258858297422680 20639110737 20639110769 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
