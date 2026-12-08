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

/-- Prime counts and logarithm checkpoints from `681989480` through `682394623`. -/
def gs2041 : List (ℕ × ℕ × ℕ) := [(21155, 20340555807, 20340555812), (21338, 0, 0), (20992, 0, 0),
  (20993, 0, 0), (21073, 0, 0), (20830, 0, 0), (21155, 0, 0), (21481, 0, 0), (21684, 0, 0), (21562,
  0, 0), (20524, 0, 0), (20159, 0, 0), (19853, 0, 0), (19691, 0, 0), (19284, 0, 0), (18572, 0, 0),
  (19101, 0, 0), (18369, 0, 0), (18694, 0, 0), (18633, 0, 0)]

theorem chunk2041 : resEqT (outerT3 2 1 1 10 681989480 681958405633489281 681960656878151359
  20340524770 20340524812 gs2041)
    682394623 682361499399337701 682363751234551501 20341118654 20341118695 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
