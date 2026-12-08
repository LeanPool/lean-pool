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

/-- Prime counts and logarithm checkpoints from `980037233` through `980446260`. -/
def gs2765 : List (ℕ × ℕ × ℕ) := [(22919, 20703124505, 20703124510), (23043, 0, 0), (23209, 0, 0),
  (23106, 0, 0), (23685, 0, 0), (23043, 0, 0), (22899, 0, 0), (23043, 0, 0), (22071, 0, 0), (22422,
  0, 0), (22360, 0, 0), (21657, 0, 0), (21408, 0, 0), (21718, 0, 0), (22609, 0, 0), (23044, 0, 0),
  (23126, 0, 0), (23665, 0, 0)]

theorem chunk2765 : resEqT (outerT3 2 1 1 10 980037233 979997541440997247 980000202409880456
  20703101107 20703101137 gs2765)
    980446260 980406700727644045 980409362155273640 20703518377 20703518409 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
