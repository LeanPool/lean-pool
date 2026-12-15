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

/-- Prime counts and logarithm checkpoints from `844450890` through `844869616`. -/
def gs2436 : List (ℕ × ℕ × ℕ) := [(23076, 20554224464, 20554224469), (23814, 0, 0), (23916, 0, 0),
  (24156, 0, 0), (24646, 0, 0), (24404, 0, 0), (24570, 0, 0), (24450, 0, 0), (25356, 0, 0), (25498,
  0, 0), (24906, 0, 0), (25436, 0, 0), (25272, 0, 0), (24988, 0, 0), (25272, 0, 0), (24890, 0, 0),
  (24076, 0, 0)]

theorem chunk2436 : resEqT (outerT3 2 1 1 10 844450890 844427542034000594 844430029782172214
  20554197120 20554197158 gs2436)
    844869616 844845948037160019 844848436379619124 20554692857 20554692888 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
