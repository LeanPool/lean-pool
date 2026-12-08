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

/-- Prime counts and logarithm checkpoints from `845684922` through `846104770`. -/
def gs2439 : List (ℕ × ℕ × ℕ) := [(25210, 20555687223, 20555687228), (25658, 0, 0), (25236, 0, 0),
  (24484, 0, 0), (24858, 0, 0), (23940, 0, 0), (24494, 0, 0), (24798, 0, 0), (24600, 0, 0), (25066,
  0, 0), (24962, 0, 0), (24208, 0, 0), (23876, 0, 0), (24610, 0, 0), (24510, 0, 0), (24980, 0, 0),
  (24358, 0, 0)]

theorem chunk2439 : resEqT (outerT3 2 1 1 10 845684922 845660076284679245 845662565786838793
  20555657397 20555657432 gs2439)
    846104770 846080814259590078 846083304359835760 20556153737 20556153772 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
