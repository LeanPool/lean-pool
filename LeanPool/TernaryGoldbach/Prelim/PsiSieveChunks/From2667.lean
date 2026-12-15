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

/-- Prime counts and logarithm checkpoints from `939574767` through `939981846`. -/
def gs2667 : List (ℕ × ℕ × ℕ) := [(20146, 20660959394, 20660959399), (20682, 0, 0), (20104, 0, 0),
  (19339, 0, 0), (19257, 0, 0), (20186, 0, 0), (19649, 0, 0), (19815, 0, 0), (20207, 0, 0), (19670,
  0, 0), (18947, 0, 0), (19133, 0, 0), (18844, 0, 0), (18637, 0, 0), (19153, 0, 0), (18906, 0, 0),
  (19236, 0, 0), (18699, 0, 0), (18761, 0, 0), (18720, 0, 0), (18988, 0, 0)]

theorem chunk2667 : resEqT (outerT3 2 1 1 10 939574767 939533608063771308 939536219037002191
  20660937938 20660937972 gs2667)
    939981846 939939930134274922 939942541513763050 20661371103 20661371136 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
