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

/-- Prime counts and logarithm checkpoints from `513309966` through `513711580`. -/
def gs1627 : List (ℕ × ℕ × ℕ) := [(11031, 20056411930, 20056411935), (11272, 0, 0), (11834, 0, 0),
  (11593, 0, 0), (11553, 0, 0), (11573, 0, 0), (11313, 0, 0), (10871, 0, 0), (11172, 0, 0), (10931,
  0, 0), (11132, 0, 0), (11513, 0, 0), (11212, 0, 0), (11293, 0, 0), (11252, 0, 0), (11633, 0, 0),
  (12115, 0, 0), (12095, 0, 0), (12315, 0, 0), (12135, 0, 0), (12837, 0, 0), (12536, 0, 0), (12316,
  0, 0), (12636, 0, 0), (12576, 0, 0), (12256, 0, 0), (12475, 0, 0), (12336, 0, 0), (12596, 0, 0),
  (11895, 0, 0), (12295, 0, 0), (11393, 0, 0), (11875, 0, 0), (11754, 0, 0)]

theorem chunk1627 : resEqT (outerT3 2 1 1 10 513309966 513275684942704141 513277664880105632
  20056390416 20056390472 gs1627)
    513711580 513677482188609061 513679462588188272 20057172510 20057172564 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
