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

/-- Prime counts and logarithm checkpoints from `981687905` through `982099823`. -/
def gs2769 : List (ℕ × ℕ × ℕ) := [(22776, 20704807198, 20704807203), (23086, 0, 0), (22135, 0, 0),
  (21595, 0, 0), (21534, 0, 0), (21679, 0, 0), (21927, 0, 0), (21844, 0, 0), (21638, 0, 0), (21948,
  0, 0), (22486, 0, 0), (21865, 0, 0), (21679, 0, 0), (21927, 0, 0), (21245, 0, 0), (20892, 0, 0),
  (20850, 0, 0), (20230, 0, 0), (20582, 0, 0)]

theorem chunk2769 : resEqT (outerT3 2 1 1 10 981687905 981648017484564864 981650680270502346
  20704783986 20704784014 gs2769)
    982099823 982057769093584771 982060432317180658 20705203499 20705203528 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
