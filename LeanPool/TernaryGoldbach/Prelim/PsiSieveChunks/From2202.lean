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

/-- Prime counts and logarithm checkpoints from `748408536` through `748812035`. -/
def gs2202 : List (ℕ × ℕ × ℕ) := [(21885, 20433488797, 20433488802), (21804, 0, 0), (21272, 0, 0),
  (21251, 0, 0), (21252, 0, 0), (21354, 0, 0), (21579, 0, 0), (21190, 0, 0), (20741, 0, 0), (20230,
  0, 0), (19842, 0, 0), (19208, 0, 0), (19025, 0, 0), (19494, 0, 0), (19842, 0, 0), (18759, 0, 0),
  (18821, 0, 0), (18943, 0, 0), (18759, 0, 0), (18248, 0, 0)]

theorem chunk2202 : resEqT (outerT3 2 1 1 10 748408536 748375707738369613 748378066705826772
  20433459537 20433459577 gs2202)
    748812035 748776310739068367 748778670236909817 20433998539 20433998572 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
