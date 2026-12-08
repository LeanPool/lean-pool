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

/-- Prime counts and logarithm checkpoints from `226303002` through `226704857`. -/
def gs921 : List (ℕ × ℕ × ℕ) := [(11139, 19237434594, 19237434599), (11466, 0, 0), (11601, 0, 0),
  (11659, 0, 0), (11466, 0, 0), (11043, 0, 0), (11351, 0, 0), (11197, 0, 0), (10659, 0, 0), (11120,
  0, 0), (10639, 0, 0), (11043, 0, 0), (11390, 0, 0), (11313, 0, 0), (11486, 0, 0), (11697, 0, 0),
  (11524, 0, 0), (11448, 0, 0), (11236, 0, 0), (11024, 0, 0), (11294, 0, 0), (11505, 0, 0), (11371,
  0, 0), (11024, 0, 0), (10851, 0, 0), (10929, 0, 0), (10562, 0, 0), (10544, 0, 0), (10947, 0, 0),
  (11275, 0, 0), (10852, 0, 0), (11043, 0, 0), (11237, 0, 0), (10851, 0, 0), (10948, 0, 0), (11121,
  0, 0)]

theorem chunk921 : resEqT (outerT3 2 1 1 10 226303002 226284054713206641 226285377844520494
  19237385311 19237385440 gs921)
    226704857 226686307257316712 226687631420889993 19239159477 19239159602 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
