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

/-- Prime counts and logarithm checkpoints from `799749141` through `800157045`. -/
def gs2328 : List (ℕ × ℕ × ℕ) := [(25380, 20499840395, 20499840400), (26179, 0, 0), (26241, 0, 0),
  (26015, 0, 0), (26425, 0, 0), (26118, 0, 0), (25708, 0, 0), (24929, 0, 0), (25134, 0, 0), (24703,
  0, 0), (24786, 0, 0), (25032, 0, 0), (24765, 0, 0), (24765, 0, 0), (25933, 0, 0), (25791, 0, 0)]

theorem chunk2328 : resEqT (outerT3 2 1 1 10 799749141 799717961820507348 799720379494441070
  20499808644 20499808679 gs2328)
    800157045 800126507275369955 800128925585078954 20500318555 20500318590 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
