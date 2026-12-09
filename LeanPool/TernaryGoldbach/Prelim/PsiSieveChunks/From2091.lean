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

/-- Prime counts and logarithm checkpoints from `702611490` through `703013082`. -/
def gs2091 : List (ℕ × ℕ × ℕ) := [(21556, 20370345328, 20370345333), (21596, 0, 0), (21874, 0, 0),
  (22050, 0, 0), (21774, 0, 0), (21876, 0, 0), (22304, 0, 0), (22350, 0, 0), (22576, 0, 0), (22412,
  0, 0), (21960, 0, 0), (22918, 0, 0), (22650, 0, 0), (22134, 0, 0), (22388, 0, 0), (23322, 0, 0),
  (22998, 0, 0), (22854, 0, 0)]

theorem chunk2091 : resEqT (outerT3 2 1 1 10 702611490 702590875716357491 702593160599646760
  20370314630 20370314672 gs2091)
    703013082 702990587335280228 702992872842141099 20370886039 20370886078 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
