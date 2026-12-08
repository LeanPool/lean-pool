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

/-- Prime counts and logarithm checkpoints from `892284874` through `892685557`. -/
def gs2552 : List (ℕ × ℕ × ℕ) := [(13912, 20609311594, 20609311599), (13747, 0, 0), (13788, 0, 0),
  (13706, 0, 0), (13623, 0, 0), (14077, 0, 0), (14241, 0, 0), (14778, 0, 0), (14303, 0, 0), (13953,
  0, 0), (14221, 0, 0), (14798, 0, 0), (14530, 0, 0), (14572, 0, 0), (14365, 0, 0), (15148, 0, 0),
  (14675, 0, 0), (14922, 0, 0), (15231, 0, 0), (15148, 0, 0), (15005, 0, 0), (15643, 0, 0), (16055,
  0, 0), (16324, 0, 0), (16426, 0, 0), (16756, 0, 0), (16736, 0, 0)]

theorem chunk2552 : resEqT (outerT3 2 1 1 10 892284874 892239044275024887 892241599981126118
  20609295986 20609296023 gs2552)
    892685557 892642393043765439 892644949076942819 20609744938 20609744975 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
