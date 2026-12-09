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

/-- Prime counts and logarithm checkpoints from `521070333` through `521473633`. -/
def gs1648 : List (ℕ × ℕ × ℕ) := [(11763, 20071418159, 20071418164), (12224, 0, 0), (12284, 0, 0),
  (11461, 0, 0), (11160, 0, 0), (11060, 0, 0), (10839, 0, 0), (11100, 0, 0), (11482, 0, 0), (11100,
  0, 0), (11000, 0, 0), (10678, 0, 0), (11161, 0, 0), (10277, 0, 0), (10297, 0, 0), (10197, 0, 0),
  (9595, 0, 0), (9353, 0, 0), (9675, 0, 0), (9675, 0, 0), (9354, 0, 0), (9354, 0, 0), (8732, 0, 0),
  (8611, 0, 0), (8491, 0, 0), (8772, 0, 0), (8591, 0, 0), (9233, 0, 0), (9675, 0, 0), (9756, 0, 0),
  (9494, 0, 0), (9755, 0, 0), (9796, 0, 0), (10077, 0, 0), (10076, 0, 0), (9475, 0, 0), (9414, 0,
  0), (9153, 0, 0), (9254, 0, 0), (9856, 0, 0)]

theorem chunk1648 : resEqT (outerT3 2 1 1 10 521070333 521036442170046203 521038430205463475
  20071395561 20071395612 gs1648)
    521473633 521438339310025105 521440327736797944 20072169241 20072169303 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
