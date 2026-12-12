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

/-- Prime counts and logarithm checkpoints from `979636723` through `980037233`. -/
def gs2764 : List (ℕ × ℕ × ℕ) := [(22878, 20702715721, 20702715726), (21883, 0, 0), (21718, 0, 0),
  (21469, 0, 0), (22463, 0, 0), (21905, 0, 0), (21697, 0, 0), (22028, 0, 0), (21801, 0, 0), (22629,
  0, 0), (22940, 0, 0), (23146, 0, 0), (22981, 0, 0), (22547, 0, 0), (21738, 0, 0), (21470, 0, 0),
  (22070, 0, 0), (23147, 0, 0)]

theorem chunk2764 : resEqT (outerT3 2 1 1 10 979636723 979597002704770443 979599663233819318
  20702692355 20702692383 gs2764)
    980037233 979997541440997247 980000202409880456 20703101107 20703101137 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
