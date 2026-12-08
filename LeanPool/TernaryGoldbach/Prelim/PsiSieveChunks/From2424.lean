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

/-- Prime counts and logarithm checkpoints from `839522512` through `839937718`. -/
def gs2424 : List (ℕ × ℕ × ℕ) := [(26256, 20548375122, 20548375127), (27032, 0, 0), (26868, 0, 0),
  (27370, 0, 0), (26354, 0, 0), (26098, 0, 0), (24948, 0, 0), (24728, 0, 0), (24844, 0, 0), (24950,
  0, 0), (25192, 0, 0), (25920, 0, 0), (25970, 0, 0), (26148, 0, 0), (26400, 0, 0), (26128, 0, 0)]

theorem chunk2424 : resEqT (outerT3 2 1 1 10 839522512 839496185512602073 839498666251545150
  20548343832 20548343866 gs2424)
    839937718 839912006478456839 839914487843616651 20548838284 20548838318 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
