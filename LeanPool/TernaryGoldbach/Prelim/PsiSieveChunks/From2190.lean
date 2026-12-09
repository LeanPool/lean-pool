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

/-- Prime counts and logarithm checkpoints from `743450526` through `743855606`. -/
def gs2190 : List (ℕ × ℕ × ℕ) := [(27324, 20426849529, 20426849534), (26952, 0, 0), (27178, 0, 0),
  (27548, 0, 0), (27232, 0, 0), (27260, 0, 0), (26928, 0, 0), (26644, 0, 0), (26898, 0, 0), (27042,
  0, 0), (27276, 0, 0), (27639, 0, 0), (26720, 0, 0), (26250, 0, 0), (26189, 0, 0)]

theorem chunk2190 : resEqT (outerT3 2 1 1 10 743450526 743424160449352040 743426511656580369
  20426812761 20426812798 gs2190)
    743855606 743827002626538056 743829354550474632 20427357477 20427357515 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
