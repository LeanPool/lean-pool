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

/-- Prime counts and logarithm checkpoints from `942859678` through `943261288`. -/
def gs2675 : List (ℕ × ℕ × ℕ) := [(18764, 20664447924, 20664447929), (18578, 0, 0), (18785, 0, 0),
  (18784, 0, 0), (18578, 0, 0), (18392, 0, 0), (17959, 0, 0), (18144, 0, 0), (18392, 0, 0), (18536,
  0, 0), (17876, 0, 0), (18206, 0, 0), (18475, 0, 0), (17772, 0, 0), (17710, 0, 0), (18000, 0, 0),
  (18475, 0, 0), (18206, 0, 0), (18599, 0, 0), (18103, 0, 0), (17855, 0, 0), (17421, 0, 0)]

theorem chunk2675 : resEqT (outerT3 2 1 1 10 942859678 942817030808217215 942819645114959785
  20664428008 20664428043 gs2675)
    943261288 943217428702434305 943220043384729180 20664853865 20664853902 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
