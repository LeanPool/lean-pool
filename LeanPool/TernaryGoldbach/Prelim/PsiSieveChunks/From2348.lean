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

/-- Prime counts and logarithm checkpoints from `807972462` through `808374138`. -/
def gs2348 : List (ℕ × ℕ × ℕ) := [(26004, 20510070715, 20510070720), (25294, 0, 0), (25062, 0, 0),
  (26178, 0, 0), (26070, 0, 0), (27230, 0, 0), (27466, 0, 0), (27692, 0, 0), (27148, 0, 0), (27104,
  0, 0), (27150, 0, 0), (27472, 0, 0), (27336, 0, 0), (27252, 0, 0), (27218, 0, 0)]

theorem chunk2348 : resEqT (outerT3 2 1 1 10 807972462 807945887496486926 807948318178082285
  20510038517 20510038551 gs2348)
    808374138 808347314502746200 808349745833664497 20510535535 20510535568 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
