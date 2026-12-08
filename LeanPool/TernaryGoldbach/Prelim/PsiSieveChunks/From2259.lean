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

/-- Prime counts and logarithm checkpoints from `771446874` through `771851011`. -/
def gs2259 : List (ℕ × ℕ × ℕ) := [(16903, 20463800275, 20463800280), (16781, 0, 0), (16290, 0, 0),
  (16597, 0, 0), (16351, 0, 0), (16617, 0, 0), (15860, 0, 0), (16045, 0, 0), (16351, 0, 0), (16883,
  0, 0), (17764, 0, 0), (17395, 0, 0), (17640, 0, 0), (17620, 0, 0), (17334, 0, 0), (17252, 0, 0),
  (17129, 0, 0), (16884, 0, 0), (16863, 0, 0), (16310, 0, 0), (16229, 0, 0), (16617, 0, 0), (17089,
  0, 0), (17333, 0, 0)]

theorem chunk2259 : resEqT (outerT3 2 1 1 10 771446874 771408228037576236 771410610781845080
  20463778346 20463778386 gs2259)
    771851011 771812351689999154 771814734865941775 20464302079 20464302118 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
