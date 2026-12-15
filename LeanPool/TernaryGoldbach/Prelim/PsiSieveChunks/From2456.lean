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

/-- Prime counts and logarithm checkpoints from `852751336` through `853176360`. -/
def gs2456 : List (ℕ × ℕ × ℕ) := [(28446, 20564011901, 20564011906), (28416, 0, 0), (27978, 0, 0),
  (28434, 0, 0), (27900, 0, 0), (27470, 0, 0), (27648, 0, 0), (27730, 0, 0), (28074, 0, 0), (28658,
  0, 0), (28080, 0, 0), (28500, 0, 0), (28872, 0, 0), (29364, 0, 0), (29454, 0, 0)]

theorem chunk2456 : resEqT (outerT3 2 1 1 10 852751336 852723254216485683 852725754388682706
  20563978532 20563978565 gs2456)
    853176360 853147288232765961 853149789090520179 20564476819 20564476854 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
