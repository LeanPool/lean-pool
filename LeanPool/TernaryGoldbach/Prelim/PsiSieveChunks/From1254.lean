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

/-- Prime counts and logarithm checkpoints from `361308003` through `361710041`. -/
def gs1254 : List (ℕ × ℕ × ℕ) := [(10641, 19705270795, 19705270800), (10563, 0, 0), (10365, 0, 0),
  (10050, 0, 0), (10267, 0, 0), (10228, 0, 0), (10011, 0, 0), (10050, 0, 0), (10464, 0, 0), (10819,
  0, 0), (10405, 0, 0), (10445, 0, 0), (10661, 0, 0), (10622, 0, 0), (11351, 0, 0), (11036, 0, 0),
  (10878, 0, 0), (11035, 0, 0), (10859, 0, 0), (11016, 0, 0), (10799, 0, 0), (11095, 0, 0), (10800,
  0, 0), (10681, 0, 0), (10405, 0, 0), (10090, 0, 0), (10859, 0, 0), (10957, 0, 0), (10444, 0, 0),
  (11076, 0, 0), (11607, 0, 0), (11982, 0, 0), (12100, 0, 0), (11628, 0, 0), (12120, 0, 0), (11686,
  0, 0), (11943, 0, 0)]

theorem chunk1254 : resEqT (outerT3 2 1 1 10 361308003 361280628291039063 361282297025541923
  19705241307 19705241384 gs1254)
    361710041 361683296252530266 361684965603422948 19706353422 19706353492 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
