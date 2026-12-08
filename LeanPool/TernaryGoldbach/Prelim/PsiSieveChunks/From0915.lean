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

/-- Prime counts and logarithm checkpoints from `223886327` through `224295265`. -/
def gs915 : List (ℕ × ℕ × ℕ) := [(13248, 19226708181, 19226708186), (13460, 0, 0), (13440, 0, 0),
  (12729, 0, 0), (12460, 0, 0), (11979, 0, 0), (11710, 0, 0), (11576, 0, 0), (10998, 0, 0), (11230,
  0, 0), (11421, 0, 0), (11884, 0, 0), (12037, 0, 0), (12171, 0, 0), (12384, 0, 0), (12056, 0, 0),
  (12210, 0, 0), (12422, 0, 0), (12249, 0, 0), (12172, 0, 0), (11999, 0, 0), (12229, 0, 0), (12307,
  0, 0), (12230, 0, 0), (12479, 0, 0), (12269, 0, 0), (12114, 0, 0), (12326, 0, 0), (12845, 0, 0),
  (13672, 0, 0), (13826, 0, 0), (13384, 0, 0), (13422, 0, 0)]

theorem chunk915 : resEqT (outerT3 2 1 1 10 223886327 223869650136274344 223870966568248317
  19226648941 19226649085 gs915)
    224295265 224278427579885929 224279745192232410 19228473821 19228473960 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
