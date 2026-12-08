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

/-- Prime counts and logarithm checkpoints from `700115890` through `700534822`. -/
def gs2085 : List (ℕ × ℕ × ℕ) := [(25032, 20366792187, 20366792192), (24918, 0, 0), (24522, 0, 0),
  (25050, 0, 0), (25368, 0, 0), (24608, 0, 0), (23752, 0, 0), (24866, 0, 0), (24484, 0, 0), (24570,
  0, 0), (24098, 0, 0), (24298, 0, 0), (24546, 0, 0), (24756, 0, 0), (25152, 0, 0), (24660, 0, 0),
  (24252, 0, 0)]

theorem chunk2085 : resEqT (outerT3 2 1 1 10 700115890 700091535980149553 700093816690924225
  20366756415 20366756459 gs2085)
    700534822 700510934031109384 700513215467000917 20367354610 20367354653 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
