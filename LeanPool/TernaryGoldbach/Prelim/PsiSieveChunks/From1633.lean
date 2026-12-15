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

/-- Prime counts and logarithm checkpoints from `515371776` through `515674746`. -/
def gs1633 : List (ℕ × ℕ × ℕ) := [(7463, 20060413572, 20060413577), (7282, 0, 0), (6941, 0, 0),
  (6841, 0, 0), (6641, 0, 0), (6760, 0, 0), (7022, 0, 0), (7041, 0, 0), (6781, 0, 0), (7002, 0, 0),
  (7121, 0, 0), (7904, 0, 0), (7744, 0, 0), (7583, 0, 0), (7182, 0, 0), (7243, 0, 0), (6861, 0, 0),
  (6841, 0, 0), (6841, 0, 0), (7001, 0, 0), (7523, 0, 0), (7182, 0, 0), (7503, 0, 0), (7523, 0, 0),
  (8045, 0, 0), (8265, 0, 0), (8406, 0, 0), (8406, 0, 0), (8286, 0, 0), (8405, 0, 0), (8466, 0, 0),
  (8366, 0, 0), (8526, 0, 0), (8667, 0, 0), (8286, 0, 0), (8024, 0, 0), (7523, 0, 0), (7764, 0, 0),
  (7925, 0, 0), (7784, 0, 0)]

theorem chunk1633 : resEqT (outerT3 2 1 1 10 515371776 515333835903282103 515335817700236063
  20060399068 20060399120 gs1633)
    515674746 515637293896382248 515639275917312835 20060986761 20060986813 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
