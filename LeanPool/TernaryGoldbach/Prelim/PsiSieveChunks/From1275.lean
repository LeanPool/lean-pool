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

/-- Prime counts and logarithm checkpoints from `369817855` through `370218808`. -/
def gs1275 : List (ℕ × ℕ × ℕ) := [(11818, 19728553112, 19728553117), (12074, 0, 0), (11384, 0, 0),
  (12035, 0, 0), (12588, 0, 0), (12232, 0, 0), (12666, 0, 0), (13062, 0, 0), (13100, 0, 0), (13061,
  0, 0), (12884, 0, 0), (13002, 0, 0), (13002, 0, 0), (13041, 0, 0), (13022, 0, 0), (12667, 0, 0),
  (12548, 0, 0), (13160, 0, 0), (12844, 0, 0), (12865, 0, 0), (12883, 0, 0), (12726, 0, 0), (12292,
  0, 0), (11799, 0, 0), (11759, 0, 0), (11898, 0, 0), (11779, 0, 0), (12134, 0, 0), (12371, 0, 0),
  (12647, 0, 0), (12845, 0, 0), (12765, 0, 0)]

theorem chunk1275 : resEqT (outerT3 2 1 1 10 369817855 369791211837660948 369792895996705507
  19728521121 19728521196 gs1275)
    370218808 370193092491545010 370194777341943269 19729604724 19729604795 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
