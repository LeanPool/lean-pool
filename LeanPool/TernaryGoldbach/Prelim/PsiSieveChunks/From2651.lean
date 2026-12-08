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

/-- Prime counts and logarithm checkpoints from `932959132` through `933365555`. -/
def gs2651 : List (ℕ × ℕ × ℕ) := [(21501, 20653894998, 20653895003), (22018, 0, 0), (21543, 0, 0),
  (21852, 0, 0), (22059, 0, 0), (22782, 0, 0), (21915, 0, 0), (22390, 0, 0), (23050, 0, 0), (22658,
  0, 0), (23113, 0, 0), (22658, 0, 0), (23072, 0, 0), (23588, 0, 0), (23360, 0, 0), (23237, 0, 0),
  (23134, 0, 0), (22493, 0, 0)]

theorem chunk2651 : resEqT (outerT3 2 1 1 10 932959132 932919544850309458 932922147528586872
  20653871937 20653871973 gs2651)
    933365555 933327607455365467 933330210612224284 20654307474 20654307501 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
