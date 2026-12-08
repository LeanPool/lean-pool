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

/-- Prime counts and logarithm checkpoints from `839937718` through `840341478`. -/
def gs2425 : List (ℕ × ℕ × ℕ) := [(25932, 20548869173, 20548869178), (25178, 0, 0), (24682, 0, 0),
  (24612, 0, 0), (25566, 0, 0), (24894, 0, 0), (25214, 0, 0), (25792, 0, 0), (24794, 0, 0), (24754,
  0, 0), (25190, 0, 0), (25930, 0, 0), (25406, 0, 0), (24960, 0, 0), (25080, 0, 0), (25776, 0, 0)]

theorem chunk2425 : resEqT (outerT3 2 1 1 10 839937718 839912006478456839 839914487843616651
  20548838284 20548838318 gs2425)
    840341478 840316103797511399 840318585753770190 20549318872 20549318906 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
