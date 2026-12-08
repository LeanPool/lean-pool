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

/-- Prime counts and logarithm checkpoints from `888606221` through `889021104`. -/
def gs2543 : List (ℕ × ℕ × ℕ) := [(21410, 20605188840, 20605188845), (21904, 0, 0), (21842, 0, 0),
  (21739, 0, 0), (21389, 0, 0), (21719, 0, 0), (21327, 0, 0), (21575, 0, 0), (21677, 0, 0), (21925,
  0, 0), (21698, 0, 0), (22008, 0, 0), (22234, 0, 0), (22440, 0, 0), (22605, 0, 0), (21986, 0, 0),
  (22008, 0, 0), (21863, 0, 0), (21534, 0, 0)]

theorem chunk2543 : resEqT (outerT3 2 1 1 10 888606221 888568012434962303 888570564286070106
  20605164732 20605164765 gs2543)
    889021104 888982922475393387 888985474821639325 20605631516 20605631549 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
