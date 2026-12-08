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

/-- Prime counts and logarithm checkpoints from `865536612` through `865942731`. -/
def gs2487 : List (ℕ × ℕ × ℕ) := [(28786, 20578893488, 20578893493), (28730, 0, 0), (28704, 0, 0),
  (28488, 0, 0), (29046, 0, 0), (29164, 0, 0), (29982, 0, 0), (29278, 0, 0), (29635, 0, 0), (29388,
  0, 0), (29820, 0, 0), (28874, 0, 0), (28400, 0, 0), (27824, 0, 0)]

theorem chunk2487 : resEqT (outerT3 2 1 1 10 865536612 865508413729809059 865510933035830127
  20578860218 20578860250 gs2487)
    865942731 865912545663674131 865915065628226677 20579329317 20579329351 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
