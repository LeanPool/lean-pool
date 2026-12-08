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

/-- Prime counts and logarithm checkpoints from `734367399` through `734774423`. -/
def gs2168 : List (ℕ × ℕ × ℕ) := [(22396, 20414550499, 20414550504), (22743, 0, 0), (22559, 0, 0),
  (23069, 0, 0), (22702, 0, 0), (23273, 0, 0), (23151, 0, 0), (22437, 0, 0), (22539, 0, 0), (22865,
  0, 0), (21865, 0, 0), (22212, 0, 0), (22702, 0, 0), (22580, 0, 0), (22498, 0, 0), (22233, 0, 0),
  (22661, 0, 0), (22539, 0, 0)]

theorem chunk2168 : resEqT (outerT3 2 1 1 10 734367399 734335597100465651 734337934137898789
  20414519986 20414520024 gs2168)
    734774423 734742055390603394 734744393041397669 20415074084 20415074123 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
