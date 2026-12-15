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

/-- Prime counts and logarithm checkpoints from `954690347` through `955092425`. -/
def gs2704 : List (ℕ × ℕ × ℕ) := [(22083, 20676920730, 20676920735), (21546, 0, 0), (21919, 0, 0),
  (22187, 0, 0), (22766, 0, 0), (22663, 0, 0), (22931, 0, 0), (22683, 0, 0), (22436, 0, 0), (22001,
  0, 0), (22518, 0, 0), (22332, 0, 0), (22518, 0, 0), (21981, 0, 0), (21877, 0, 0), (22270, 0, 0),
  (22704, 0, 0), (22663, 0, 0)]

theorem chunk2704 : resEqT (outerT3 2 1 1 10 954690347 954650634755190848 954653261396066202
  20676897586 20676897618 gs2704)
    955092425 955053527982088298 955056155079218352 20677318658 20677318690 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
