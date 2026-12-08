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

/-- Prime counts and logarithm checkpoints from `698023252` through `698434542`. -/
def gs2080 : List (ℕ × ℕ × ℕ) := [(23064, 20363796011, 20363796016), (23310, 0, 0), (23012, 0, 0),
  (23152, 0, 0), (22710, 0, 0), (23988, 0, 0), (24368, 0, 0), (23872, 0, 0), (24114, 0, 0), (23628,
  0, 0), (24138, 0, 0), (24948, 0, 0), (24944, 0, 0), (25392, 0, 0), (25596, 0, 0), (25428, 0, 0),
  (25626, 0, 0)]

theorem chunk2080 : resEqT (outerT3 2 1 1 10 698023252 698000677114984693 698002954204529251
  20363762953 20363762993 gs2080)
    698434542 698409261213044265 698411538999164136 20364352000 20364352038 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
