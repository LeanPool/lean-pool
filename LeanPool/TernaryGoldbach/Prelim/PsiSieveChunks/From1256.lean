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

/-- Prime counts and logarithm checkpoints from `362112811` through `362517654`. -/
def gs1256 : List (ℕ × ℕ × ℕ) := [(11155, 19707497156, 19707497161), (11411, 0, 0), (11254, 0, 0),
  (11411, 0, 0), (11096, 0, 0), (10387, 0, 0), (11017, 0, 0), (11194, 0, 0), (11372, 0, 0), (11628,
  0, 0), (11629, 0, 0), (12219, 0, 0), (12377, 0, 0), (12397, 0, 0), (12377, 0, 0), (11747, 0, 0),
  (12535, 0, 0), (12278, 0, 0), (12338, 0, 0), (12279, 0, 0), (12180, 0, 0), (12417, 0, 0), (12456,
  0, 0), (12220, 0, 0), (12338, 0, 0), (12653, 0, 0), (12397, 0, 0), (12141, 0, 0), (12792, 0, 0),
  (12358, 0, 0), (11333, 0, 0), (11608, 0, 0), (12043, 0, 0), (11806, 0, 0)]

theorem chunk1256 : resEqT (outerT3 2 1 1 10 362112811 362085908130819621 362087578100047599
  19707466316 19707466391 gs1256)
    362517654 362491163880869776 362492834527857856 19708583693 19708583768 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
