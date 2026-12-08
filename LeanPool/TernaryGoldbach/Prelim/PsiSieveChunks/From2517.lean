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

/-- Prime counts and logarithm checkpoints from `877920229` through `878341849`. -/
def gs2517 : List (ℕ × ℕ × ℕ) := [(23559, 20593093124, 20593093129), (22612, 0, 0), (22818, 0, 0),
  (22715, 0, 0), (22653, 0, 0), (22653, 0, 0), (23313, 0, 0), (24033, 0, 0), (23621, 0, 0), (24033,
  0, 0), (24630, 0, 0), (23725, 0, 0), (23601, 0, 0), (23703, 0, 0), (23581, 0, 0), (23498, 0, 0),
  (23250, 0, 0), (23622, 0, 0)]

theorem chunk2517 : resEqT (outerT3 2 1 1 10 877920229 877884529037438190 877887067614653234
  20593066273 20593066309 gs2517)
    878341849 878306135528452556 878308674652363803 20593546407 20593546441 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
