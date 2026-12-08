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

/-- Prime counts and logarithm checkpoints from `896370426` through `896774929`. -/
def gs2562 : List (ℕ × ℕ × ℕ) := [(15874, 20613882014, 20613882019), (15873, 0, 0), (15914, 0, 0),
  (16100, 0, 0), (15894, 0, 0), (16203, 0, 0), (16451, 0, 0), (15873, 0, 0), (16224, 0, 0), (16182,
  0, 0), (16677, 0, 0), (17214, 0, 0), (17192, 0, 0), (17070, 0, 0), (16141, 0, 0), (16265, 0, 0),
  (16286, 0, 0), (15832, 0, 0), (15564, 0, 0), (15296, 0, 0), (15874, 0, 0), (15956, 0, 0), (16677,
  0, 0), (16080, 0, 0), (15791, 0, 0)]

theorem chunk2562 : resEqT (outerT3 2 1 1 10 896370426 896326421150992691 896328980963710437
  20613864287 20613864327 gs2562)
    896774929 896731013710313080 896733573877819886 20614315456 20614315489 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
