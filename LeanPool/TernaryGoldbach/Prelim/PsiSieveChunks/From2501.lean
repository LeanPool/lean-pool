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

/-- Prime counts and logarithm checkpoints from `871287781` through `871707516`. -/
def gs2501 : List (ℕ × ℕ × ℕ) := [(29664, 20585516926, 20585516931), (28656, 0, 0), (28718, 0, 0),
  (28203, 0, 0), (27956, 0, 0), (27627, 0, 0), (27668, 0, 0), (27957, 0, 0), (27277, 0, 0), (27606,
  0, 0), (28018, 0, 0), (27524, 0, 0), (27442, 0, 0), (27607, 0, 0), (27812, 0, 0)]

theorem chunk2501 : resEqT (outerT3 2 1 1 10 871287781 871258410587080127 871260938981647589
  20585482868 20585482901 gs2501)
    871707516 871675682893480500 871678211939425470 20585964493 20585964526 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
