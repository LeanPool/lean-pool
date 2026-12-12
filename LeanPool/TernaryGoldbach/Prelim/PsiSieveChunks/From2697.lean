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

/-- Prime counts and logarithm checkpoints from `951843008` through `952250859`. -/
def gs2697 : List (ℕ × ℕ × ℕ) := [(18255, 20673929847, 20673929852), (18566, 0, 0), (18793, 0, 0),
  (18731, 0, 0), (18670, 0, 0), (18648, 0, 0), (18669, 0, 0), (18835, 0, 0), (19207, 0, 0), (19207,
  0, 0), (20034, 0, 0), (19455, 0, 0), (19620, 0, 0), (19744, 0, 0), (19166, 0, 0), (19455, 0, 0),
  (19703, 0, 0), (20427, 0, 0), (21026, 0, 0), (20758, 0, 0), (20882, 0, 0)]

theorem chunk2697 : resEqT (outerT3 2 1 1 10 951843008 951799559905375146 951802183633026235
  20673910653 20673910688 gs2697)
    952250859 952209279503456830 952211903636363512 20674339048 20674339083 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
