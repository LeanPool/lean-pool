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

/-- Prime counts and logarithm checkpoints from `332322734` through `332734646`. -/
def gs1183 : List (ℕ × ℕ × ℕ) := [(11499, 19621651744, 19621651749), (11224, 0, 0), (11283, 0, 0),
  (11028, 0, 0), (11283, 0, 0), (11362, 0, 0), (11283, 0, 0), (11480, 0, 0), (11322, 0, 0), (11578,
  0, 0), (12244, 0, 0), (12304, 0, 0), (11931, 0, 0), (11931, 0, 0), (11813, 0, 0), (11499, 0, 0),
  (11754, 0, 0), (11912, 0, 0), (11950, 0, 0), (11951, 0, 0), (12166, 0, 0), (12441, 0, 0), (12147,
  0, 0), (12657, 0, 0), (12834, 0, 0), (13011, 0, 0), (13108, 0, 0), (12500, 0, 0), (12363, 0, 0),
  (12893, 0, 0), (12932, 0, 0), (13383, 0, 0), (13050, 0, 0), (13796, 0, 0)]

theorem chunk1183 : resEqT (outerT3 2 1 1 10 332322734 332297774098477770 332299380313909490
  19621617106 19621617182 gs1183)
    332734646 332712097271699911 332713704259844332 19622855832 19622855914 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
