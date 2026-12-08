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

/-- Prime counts and logarithm checkpoints from `845278260` through `845684922`. -/
def gs2438 : List (ℕ × ℕ × ℕ) := [(24712, 20555205665, 20555205670), (24834, 0, 0), (24552, 0, 0),
  (24842, 0, 0), (25242, 0, 0), (26026, 0, 0), (25730, 0, 0), (26410, 0, 0), (26210, 0, 0), (26290,
  0, 0), (25908, 0, 0), (25364, 0, 0), (24606, 0, 0), (24892, 0, 0), (25790, 0, 0), (25254, 0, 0)]

theorem chunk2438 : resEqT (outerT3 2 1 1 10 845278260 845254826516654834 845257315425465432
  20555176415 20555176449 gs2438)
    845684922 845660076284679245 845662565786838793 20555657397 20555657432 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
