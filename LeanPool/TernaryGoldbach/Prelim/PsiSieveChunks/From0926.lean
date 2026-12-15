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

/-- Prime counts and logarithm checkpoints from `228266029` through `228638652`. -/
def gs926 : List (ℕ × ℕ × ℕ) := [(9816, 19246065300, 19246065305), (9239, 0, 0), (9181, 0, 0),
  (9181, 0, 0), (9374, 0, 0), (9854, 0, 0), (9239, 0, 0), (9643, 0, 0), (9528, 0, 0), (8873, 0, 0),
  (8892, 0, 0), (8758, 0, 0), (8912, 0, 0), (8680, 0, 0), (8989, 0, 0), (9528, 0, 0), (9470, 0, 0),
  (9451, 0, 0), (9219, 0, 0), (9278, 0, 0), (9720, 0, 0), (9643, 0, 0), (9605, 0, 0), (9913, 0, 0),
  (9489, 0, 0), (9471, 0, 0), (9123, 0, 0), (9028, 0, 0), (9547, 0, 0), (9412, 0, 0), (8913, 0, 0),
  (8989, 0, 0), (9528, 0, 0), (9470, 0, 0), (9566, 0, 0), (9124, 0, 0), (9355, 0, 0), (9317, 0, 0),
  (8912, 0, 0), (9393, 0, 0)]

theorem chunk926 : resEqT (outerT3 2 1 1 10 228266029 228245628900501110 228246956949641475
  19246022251 19246022349 gs926)
    228638652 228618516798951578 228619845639516865 19247653327 19247653429 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
