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

/-- Prime counts and logarithm checkpoints from `980866372` through `981271937`. -/
def gs2767 : List (ℕ × ℕ × ℕ) := [(21077, 20703968278, 20703968283), (21326, 0, 0), (21015, 0, 0),
  (21181, 0, 0), (20726, 0, 0), (20642, 0, 0), (21078, 0, 0), (20911, 0, 0), (20747, 0, 0), (21553,
  0, 0), (21264, 0, 0), (21409, 0, 0), (22071, 0, 0), (21471, 0, 0), (21989, 0, 0), (21740, 0, 0),
  (21471, 0, 0), (21968, 0, 0), (21926, 0, 0)]

theorem chunk2767 : resEqT (outerT3 2 1 1 10 980866372 980824812379285188 980827474263087806
  20703946778 20703946807 gs2767)
    981271937 981231628083886176 981234290395696692 20704360167 20704360200 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
