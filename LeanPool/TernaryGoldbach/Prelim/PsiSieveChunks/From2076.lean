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

/-- Prime counts and logarithm checkpoints from `696364606` through `696775282`. -/
def gs2076 : List (ℕ × ℕ × ℕ) := [(20066, 20361412753, 20361412758), (19678, 0, 0), (19770, 0, 0),
  (19850, 0, 0), (20320, 0, 0), (19956, 0, 0), (19844, 0, 0), (20116, 0, 0), (20504, 0, 0), (21000,
  0, 0), (21366, 0, 0), (21610, 0, 0), (21530, 0, 0), (21246, 0, 0), (21664, 0, 0), (20894, 0, 0),
  (20706, 0, 0), (20376, 0, 0), (20290, 0, 0), (19890, 0, 0)]

theorem chunk2076 : resEqT (outerT3 2 1 1 10 696364606 696345262171512377 696347536736876803
  20361383920 20361383961 gs2076)
    696775282 696755753339470619 696758028500127005 20361973486 20361973529 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
