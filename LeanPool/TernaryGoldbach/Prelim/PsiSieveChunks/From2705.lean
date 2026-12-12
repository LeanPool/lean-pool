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

/-- Prime counts and logarithm checkpoints from `955092425` through `955512792`. -/
def gs2705 : List (ℕ × ℕ × ℕ) := [(22912, 20677342660, 20677342665), (23407, 0, 0), (23077, 0, 0),
  (23283, 0, 0), (22829, 0, 0), (22870, 0, 0), (22415, 0, 0), (22725, 0, 0), (22891, 0, 0), (22891,
  0, 0), (23759, 0, 0), (23862, 0, 0), (23987, 0, 0), (23987, 0, 0), (24132, 0, 0), (23904, 0, 0),
  (23656, 0, 0), (23780, 0, 0)]

theorem chunk2705 : resEqT (outerT3 2 1 1 10 955092425 955053527982088298 955056155079218352
  20677318658 20677318690 gs2705)
    955512792 955474708517413089 955477336113063058 20677758693 20677758724 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
