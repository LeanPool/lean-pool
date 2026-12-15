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

/-- Prime counts and logarithm checkpoints from `770636030` through `771042869`. -/
def gs2257 : List (ℕ × ℕ × ℕ) := [(16392, 20462748013, 20462748018), (16554, 0, 0), (16965, 0, 0),
  (16780, 0, 0), (15859, 0, 0), (15716, 0, 0), (15327, 0, 0), (15041, 0, 0), (15286, 0, 0), (15102,
  0, 0), (15328, 0, 0), (15695, 0, 0), (15512, 0, 0), (14857, 0, 0), (14672, 0, 0), (14816, 0, 0),
  (15470, 0, 0), (15307, 0, 0), (14796, 0, 0), (14979, 0, 0), (15471, 0, 0), (15859, 0, 0), (16249,
  0, 0), (16289, 0, 0), (16248, 0, 0), (16269, 0, 0)]

theorem chunk2257 : resEqT (outerT3 2 1 1 10 770636030 770596901369519448 770599283294286613
  20462726724 20462726767 gs2257)
    771042869 771002866447297959 771005248775765954 20463254511 20463254550 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
