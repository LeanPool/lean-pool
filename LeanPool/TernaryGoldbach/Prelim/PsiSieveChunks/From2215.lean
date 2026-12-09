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

/-- Prime counts and logarithm checkpoints from `753711017` through `754120951`. -/
def gs2215 : List (ℕ × ℕ × ℕ) := [(14922, 20440539381, 20440539386), (14636, 0, 0), (14922, 0, 0),
  (15638, 0, 0), (15433, 0, 0), (15249, 0, 0), (15209, 0, 0), (15269, 0, 0), (14718, 0, 0), (14411,
  0, 0), (14534, 0, 0), (14391, 0, 0), (14064, 0, 0), (13982, 0, 0), (13675, 0, 0), (13635, 0, 0),
  (14023, 0, 0), (13695, 0, 0), (13635, 0, 0), (13267, 0, 0), (13512, 0, 0), (13450, 0, 0), (13614,
  0, 0), (13185, 0, 0), (13492, 0, 0), (13328, 0, 0), (13164, 0, 0), (13451, 0, 0), (13430, 0, 0)]

theorem chunk2215 : resEqT (outerT3 2 1 1 10 753711017 753671032077679721 753673397196447487
  20440519567 20440519606 gs2215)
    754120951 754079377580693456 754081743075537886 20441063301 20441063349 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
