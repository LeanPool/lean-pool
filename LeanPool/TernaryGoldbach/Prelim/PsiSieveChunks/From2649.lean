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

/-- Prime counts and logarithm checkpoints from `932137823` through `932539932`. -/
def gs2649 : List (ℕ × ℕ × ℕ) := [(20777, 20653013527, 20653013532), (20881, 0, 0), (21562, 0, 0),
  (21274, 0, 0), (21603, 0, 0), (21129, 0, 0), (21005, 0, 0), (21212, 0, 0), (21438, 0, 0), (21274,
  0, 0), (21025, 0, 0), (20943, 0, 0), (21274, 0, 0), (21397, 0, 0), (21894, 0, 0), (21108, 0, 0),
  (21501, 0, 0), (20860, 0, 0), (19952, 0, 0)]

theorem chunk2649 : resEqT (outerT3 2 1 1 10 932137823 932097538717943286 932100140496187163
  20652991224 20652991260 gs2649)
    932539932 932500379296206861 932502981517536922 20653422517 20653422545 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
