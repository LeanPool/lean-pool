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

/-- Prime counts and logarithm checkpoints from `515095215` through `515371776`. -/
def gs1632 : List (ℕ × ℕ × ℕ) := [(6320, 20059874592, 20059874597), (6600, 0, 0), (6279, 0, 0),
  (6238, 0, 0), (5979, 0, 0), (5958, 0, 0), (6419, 0, 0), (6700, 0, 0), (6560, 0, 0), (6620, 0, 0),
  (6540, 0, 0), (6540, 0, 0), (7041, 0, 0), (7303, 0, 0), (7683, 0, 0), (7483, 0, 0), (7262, 0, 0),
  (7302, 0, 0), (7001, 0, 0), (6600, 0, 0), (6600, 0, 0), (7142, 0, 0), (6720, 0, 0), (7323, 0, 0),
  (7182, 0, 0), (7121, 0, 0), (6941, 0, 0), (6741, 0, 0), (7222, 0, 0), (7041, 0, 0), (6681, 0, 0),
  (7182, 0, 0), (7342, 0, 0), (6941, 0, 0), (7322, 0, 0), (7383, 0, 0), (7202, 0, 0), (7342, 0, 0),
  (7062, 0, 0), (7643, 0, 0)]

theorem chunk1632 : resEqT (outerT3 2 1 1 10 515095215 515056143608536695 515058125218789300
  20059862297 20059862351 gs1632)
    515371776 515333835903282103 515335817700236063 20060399068 20060399120 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
