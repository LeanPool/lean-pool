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

/-- Prime counts and logarithm checkpoints from `673360422` through `673764876`. -/
def gs2020 : List (ℕ × ℕ × ℕ) := [(21960, 20327823899, 20327823904), (21756, 0, 0), (22458, 0, 0),
  (22204, 0, 0), (22212, 0, 0), (22790, 0, 0), (22000, 0, 0), (22536, 0, 0), (22478, 0, 0), (22696,
  0, 0), (23016, 0, 0), (23030, 0, 0), (22380, 0, 0), (22708, 0, 0), (22866, 0, 0), (22470, 0, 0),
  (22400, 0, 0), (22494, 0, 0)]

theorem chunk2020 : resEqT (outerT3 2 1 1 10 673360422 673338574314871248 673340810785696392
  20327791269 20327791312 gs2020)
    673764876 673742737102858348 673744974237455939 20328391739 20328391781 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
