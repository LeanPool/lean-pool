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

/-- Prime counts and logarithm checkpoints from `844869616` through `845278260`. -/
def gs2437 : List (ℕ × ℕ × ℕ) := [(24516, 20554721887, 20554721892), (24416, 0, 0), (24568, 0, 0),
  (25080, 0, 0), (24612, 0, 0), (23978, 0, 0), (24052, 0, 0), (23484, 0, 0), (23694, 0, 0), (23576,
  0, 0), (23668, 0, 0), (23558, 0, 0), (24420, 0, 0), (24024, 0, 0), (23436, 0, 0), (23728, 0, 0),
  (23834, 0, 0)]

theorem chunk2437 : resEqT (outerT3 2 1 1 10 844869616 844845948037160019 844848436379619124
  20554692857 20554692888 gs2437)
    845278260 845254826516654834 845257315425465432 20555176415 20555176449 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
