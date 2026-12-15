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

/-- Prime counts and logarithm checkpoints from `918443562` through `918866910`. -/
def gs2616 : List (ℕ × ℕ × ℕ) := [(26108, 20638219438, 20638219443), (26417, 0, 0), (26480, 0, 0),
  (27099, 0, 0), (26748, 0, 0), (26934, 0, 0), (26769, 0, 0), (26273, 0, 0), (26563, 0, 0), (25634,
  0, 0), (26294, 0, 0), (26542, 0, 0), (26418, 0, 0), (26109, 0, 0), (26459, 0, 0), (26501, 0, 0)]

theorem chunk2616 : resEqT (outerT3 2 1 1 10 918443562 918409058561136027 918411641072934651
  20638191000 20638191029 gs2616)
    918866910 918832992078451698 918835575182259012 20638651832 20638651862 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
