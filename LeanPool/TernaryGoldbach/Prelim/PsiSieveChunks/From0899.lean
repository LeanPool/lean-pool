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

/-- Prime counts and logarithm checkpoints from `218136531` through `218544015`. -/
def gs899 : List (ℕ × ℕ × ℕ) := [(11137, 19200682765, 19200682770), (11176, 0, 0), (10811, 0, 0),
  (11194, 0, 0), (11234, 0, 0), (11252, 0, 0), (11617, 0, 0), (11733, 0, 0), (12001, 0, 0), (12194,
  0, 0), (11982, 0, 0), (11944, 0, 0), (12021, 0, 0), (12078, 0, 0), (11579, 0, 0), (11791, 0, 0),
  (12117, 0, 0), (11502, 0, 0), (10984, 0, 0), (10620, 0, 0), (11137, 0, 0), (10965, 0, 0), (11099,
  0, 0), (10793, 0, 0), (10753, 0, 0), (10351, 0, 0), (10197, 0, 0), (9947, 0, 0), (9967, 0, 0),
  (10273, 0, 0), (10159, 0, 0), (10428, 0, 0), (10101, 0, 0), (10024, 0, 0), (10197, 0, 0), (10332,
  0, 0), (9794, 0, 0)]

theorem chunk899 : resEqT (outerT3 2 1 1 10 218136531 218118129947483379 218119433370347800
  19200631655 19200631776 gs899)
    218544015 218523877610945061 218525182105721028 19202497927 19202498061 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
