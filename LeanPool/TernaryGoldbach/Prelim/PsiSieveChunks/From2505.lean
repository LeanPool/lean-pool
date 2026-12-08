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

/-- Prime counts and logarithm checkpoints from `872946832` through `873352608`. -/
def gs2505 : List (ℕ × ℕ × ℕ) := [(29358, 20587418837, 20587418842), (28824, 0, 0), (29317, 0, 0),
  (29357, 0, 0), (28914, 0, 0), (28874, 0, 0), (29502, 0, 0), (28954, 0, 0), (28748, 0, 0), (29016,
  0, 0), (29206, 0, 0), (28788, 0, 0), (28760, 0, 0), (28158, 0, 0)]

theorem chunk2505 : resEqT (outerT3 2 1 1 10 872946832 872917099596676101 872919630592516148
  20587385196 20587385228 gs2505)
    873352608 873324857624047152 873327389277750864 20587849919 20587849952 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
