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

/-- Prime counts and logarithm checkpoints from `370622192` through `371000221`. -/
def gs1277 : List (ℕ × ℕ × ℕ) := [(10043, 19730720846, 19730720851), (11129, 0, 0), (11346, 0, 0),
  (10931, 0, 0), (11089, 0, 0), (10616, 0, 0), (10497, 0, 0), (9985, 0, 0), (10063, 0, 0), (9886, 0,
  0), (9984, 0, 0), (9708, 0, 0), (9472, 0, 0), (9234, 0, 0), (8899, 0, 0), (9255, 0, 0), (9826, 0,
  0), (9728, 0, 0), (9649, 0, 0), (9472, 0, 0), (9175, 0, 0), (9196, 0, 0), (9136, 0, 0), (9155, 0,
  0), (9156, 0, 0), (9117, 0, 0), (8780, 0, 0), (9038, 0, 0), (8919, 0, 0), (8643, 0, 0), (8860, 0,
  0), (9373, 0, 0), (9096, 0, 0), (8919, 0, 0), (8545, 0, 0), (8228, 0, 0), (8505, 0, 0), (8485, 0,
  0), (8623, 0, 0), (8268, 0, 0)]

theorem chunk1277 : resEqT (outerT3 2 1 1 10 370622192 370593732580060944 370595418065236738
  19730693715 19730693786 gs1277)
    371000221 370970183955859250 370971869931209703 19731713179 19731713251 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
