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

/-- Prime counts and logarithm checkpoints from `516220984` through `516591753`. -/
def gs1636 : List (ℕ × ℕ × ℕ) := [(7744, 20062060494, 20062060499), (7965, 0, 0), (8206, 0, 0),
  (8106, 0, 0), (8065, 0, 0), (8386, 0, 0), (8467, 0, 0), (8186, 0, 0), (8286, 0, 0), (7744, 0, 0),
  (7985, 0, 0), (8627, 0, 0), (8567, 0, 0), (8828, 0, 0), (8426, 0, 0), (8949, 0, 0), (8627, 0, 0),
  (8687, 0, 0), (8868, 0, 0), (8687, 0, 0), (8908, 0, 0), (9270, 0, 0), (9189, 0, 0), (9068, 0, 0),
  (9390, 0, 0), (9911, 0, 0), (10273, 0, 0), (10753, 0, 0), (10734, 0, 0), (10895, 0, 0), (10353, 0,
  0), (10553, 0, 0), (10774, 0, 0), (10935, 0, 0), (10673, 0, 0), (10353, 0, 0), (9831, 0, 0),
  (10433, 0, 0), (10393, 0, 0), (10674, 0, 0)]

theorem chunk1636 : resEqT (outerT3 2 1 1 10 516220984 516183287990334756 516185270375806473
  20062045473 20062045521 gs1636)
    516591753 516556829720865857 516558812445048999 20062763445 20062763501 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
