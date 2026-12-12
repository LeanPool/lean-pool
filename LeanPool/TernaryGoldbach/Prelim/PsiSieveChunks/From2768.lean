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

/-- Prime counts and logarithm checkpoints from `981271937` through `981687905`. -/
def gs2768 : List (ℕ × ℕ × ℕ) := [(22341, 20704382948, 20704382953), (22693, 0, 0), (22900, 0, 0),
  (22837, 0, 0), (22590, 0, 0), (22485, 0, 0), (22465, 0, 0), (22341, 0, 0), (23438, 0, 0), (22673,
  0, 0), (22651, 0, 0), (23211, 0, 0), (23480, 0, 0), (23045, 0, 0), (24308, 0, 0), (24411, 0, 0),
  (24722, 0, 0), (23377, 0, 0)]

theorem chunk2768 : resEqT (outerT3 2 1 1 10 981271937 981231628083886176 981234290395696692
  20704360167 20704360200 gs2768)
    981687905 981648017484564864 981650680270502346 20704783986 20704784014 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
