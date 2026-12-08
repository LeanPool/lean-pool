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

/-- Prime counts and logarithm checkpoints from `763101152` through `763509759`. -/
def gs2238 : List (ℕ × ℕ × ℕ) := [(20965, 20452928622, 20452928627), (21128, 0, 0), (21436, 0, 0),
  (20985, 0, 0), (20167, 0, 0), (19534, 0, 0), (18960, 0, 0), (18491, 0, 0), (18572, 0, 0), (18551,
  0, 0), (18634, 0, 0), (19083, 0, 0), (19023, 0, 0), (19022, 0, 0), (18306, 0, 0), (18981, 0, 0),
  (19166, 0, 0), (19370, 0, 0), (19431, 0, 0), (19370, 0, 0), (19432, 0, 0)]

theorem chunk2238 : resEqT (outerT3 2 1 1 10 763101152 763066868435585531 763069244235486281
  20452901132 20452901172 gs2238)
    763509759 763473190843821169 763475567151481748 20453436446 20453436482 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
