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

/-- Prime counts and logarithm checkpoints from `233067734` through `233472054`. -/
def gs938 : List (ℕ × ℕ × ℕ) := [(11484, 19266888943, 19266888948), (11252, 0, 0), (11157, 0, 0),
  (11195, 0, 0), (11079, 0, 0), (11021, 0, 0), (11214, 0, 0), (10868, 0, 0), (11214, 0, 0), (11002,
  0, 0), (11176, 0, 0), (10713, 0, 0), (11176, 0, 0), (11060, 0, 0), (10463, 0, 0), (9789, 0, 0),
  (10135, 0, 0), (10579, 0, 0), (10636, 0, 0), (10213, 0, 0), (10309, 0, 0), (9769, 0, 0), (9616, 0,
  0), (9576, 0, 0), (9673, 0, 0), (9712, 0, 0), (9750, 0, 0), (9558, 0, 0), (9288, 0, 0), (9211, 0,
  0), (9056, 0, 0), (9288, 0, 0), (8980, 0, 0), (8902, 0, 0), (9076, 0, 0), (9269, 0, 0), (8941, 0,
  0), (9326, 0, 0), (8845, 0, 0), (8749, 0, 0)]

theorem chunk938 : resEqT (outerT3 2 1 1 10 233067734 233048685290393950 233050025493381141
  19266839613 19266839737 gs938)
    233472054 233450185298899198 233451526412455693 19268572888 19268573004 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
