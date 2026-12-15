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

/-- Prime counts and logarithm checkpoints from `374163482` through `374529769`. -/
def gs1287 : List (ℕ × ℕ × ℕ) := [(8923, 19740227223, 19740227228), (8587, 0, 0), (7996, 0, 0),
  (8508, 0, 0), (8765, 0, 0), (8568, 0, 0), (8429, 0, 0), (8568, 0, 0), (8706, 0, 0), (8528, 0, 0),
  (8035, 0, 0), (8134, 0, 0), (8627, 0, 0), (8686, 0, 0), (8370, 0, 0), (8371, 0, 0), (8449, 0, 0),
  (9081, 0, 0), (9022, 0, 0), (8943, 0, 0), (8825, 0, 0), (8548, 0, 0), (8627, 0, 0), (8904, 0, 0),
  (9298, 0, 0), (9278, 0, 0), (9437, 0, 0), (9397, 0, 0), (9753, 0, 0), (10483, 0, 0), (10246, 0,
  0), (10147, 0, 0), (9555, 0, 0), (9950, 0, 0), (10444, 0, 0), (10285, 0, 0), (10582, 0, 0),
  (10404, 0, 0), (10207, 0, 0), (10621, 0, 0)]

theorem chunk1287 : resEqT (outerT3 2 1 1 10 374163482 374133718812916802 374135408634575655
  19740203348 19740203407 gs1287)
    374529769 374501783826625475 374503474108282230 19741181812 19741181882 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
