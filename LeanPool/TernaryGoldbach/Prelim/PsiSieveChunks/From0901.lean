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

/-- Prime counts and logarithm checkpoints from `218934003` through `219341045`. -/
def gs901 : List (ℕ × ℕ × ℕ) := [(10659, 19204329568, 19204329573), (10716, 0, 0), (10948, 0, 0),
  (10832, 0, 0), (10947, 0, 0), (10640, 0, 0), (10083, 0, 0), (9949, 0, 0), (9718, 0, 0), (9661, 0,
  0), (9967, 0, 0), (10333, 0, 0), (10026, 0, 0), (9987, 0, 0), (10045, 0, 0), (10218, 0, 0),
  (10505, 0, 0), (10948, 0, 0), (10890, 0, 0), (10756, 0, 0), (10506, 0, 0), (10333, 0, 0), (10390,
  0, 0), (10334, 0, 0), (10006, 0, 0), (9796, 0, 0), (10218, 0, 0), (10371, 0, 0), (10756, 0, 0),
  (10698, 0, 0), (10564, 0, 0), (10257, 0, 0), (10007, 0, 0), (10448, 0, 0), (11102, 0, 0), (10756,
  0, 0), (10852, 0, 0), (10910, 0, 0), (10910, 0, 0)]

theorem chunk901 : resEqT (outerT3 2 1 1 10 218934003 218915069432014089 218916374837023380
  19204280825 19204280948 gs901)
    219341045 219322219402305157 219323525819486241 19206138298 19206138423 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
