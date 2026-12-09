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

/-- Prime counts and logarithm checkpoints from `695963398` through `696364606`. -/
def gs2075 : List (ℕ × ℕ × ℕ) := [(20160, 20360836592, 20360836597), (19754, 0, 0), (19228, 0, 0),
  (19376, 0, 0), (19630, 0, 0), (19886, 0, 0), (18990, 0, 0), (19080, 0, 0), (18708, 0, 0), (18468,
  0, 0), (18642, 0, 0), (18582, 0, 0), (18786, 0, 0), (18970, 0, 0), (18678, 0, 0), (18662, 0, 0),
  (18220, 0, 0), (18942, 0, 0), (19206, 0, 0), (19550, 0, 0), (19690, 0, 0)]

theorem chunk2075 : resEqT (outerT3 2 1 1 10 695963398 695943456602408681 695945730625429410
  20360807607 20360807648 gs2075)
    696364606 696345262171512377 696347536736876803 20361383920 20361383961 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
