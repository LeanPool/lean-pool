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

/-- Prime counts and logarithm checkpoints from `677859784` through `678264318`. -/
def gs2031 : List (ℕ × ℕ × ℕ) := [(22430, 20334484103, 20334484108), (22918, 0, 0), (22063, 0, 0),
  (21759, 0, 0), (21718, 0, 0), (21271, 0, 0), (21454, 0, 0), (21210, 0, 0), (21413, 0, 0), (22369,
  0, 0), (22125, 0, 0), (23020, 0, 0), (23223, 0, 0), (22715, 0, 0), (23223, 0, 0), (23264, 0, 0),
  (24261, 0, 0), (24098, 0, 0)]

theorem chunk2031 : resEqT (outerT3 2 1 1 10 677859784 677830142906806797 677832387236552195
  20334450996 20334451037 gs2031)
    678264318 678236613904176400 678238858897916287 20335047597 20335047637 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
