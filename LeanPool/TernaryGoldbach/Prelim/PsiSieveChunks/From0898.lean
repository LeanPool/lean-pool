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

/-- Prime counts and logarithm checkpoints from `217741913` through `218136531`. -/
def gs898 : List (ℕ × ℕ × ℕ) := [(10407, 19198868826, 19198868831), (10809, 0, 0), (11367, 0, 0),
  (11232, 0, 0), (11021, 0, 0), (10291, 0, 0), (9812, 0, 0), (9600, 0, 0), (9120, 0, 0), (9389, 0,
  0), (9504, 0, 0), (9102, 0, 0), (9062, 0, 0), (8948, 0, 0), (9331, 0, 0), (8890, 0, 0), (9332, 0,
  0), (9639, 0, 0), (9735, 0, 0), (9293, 0, 0), (9696, 0, 0), (9639, 0, 0), (9889, 0, 0), (9715, 0,
  0), (9966, 0, 0), (10004, 0, 0), (9524, 0, 0), (9312, 0, 0), (9927, 0, 0), (9543, 0, 0), (9582, 0,
  0), (9524, 0, 0), (9313, 0, 0), (9523, 0, 0), (9889, 0, 0), (10273, 0, 0), (10427, 0, 0), (10561,
  0, 0), (11213, 0, 0), (11214, 0, 0)]

theorem chunk898 : resEqT (outerT3 2 1 1 10 217741913 217722807964083099 217724110449762889
  19198820965 19198821101 gs898)
    218136531 218118129947483379 218119433370347800 19200631655 19200631776 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
