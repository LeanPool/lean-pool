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

/-- Prime counts and logarithm checkpoints from `891874823` through `892284874`. -/
def gs2551 : List (ℕ × ℕ × ℕ) := [(13850, 20608851874, 20608851879), (13994, 0, 0), (14323, 0, 0),
  (15066, 0, 0), (15004, 0, 0), (15003, 0, 0), (15231, 0, 0), (14880, 0, 0), (15725, 0, 0), (15766,
  0, 0), (15540, 0, 0), (15251, 0, 0), (15602, 0, 0), (15787, 0, 0), (16405, 0, 0), (15787, 0, 0),
  (15602, 0, 0), (15870, 0, 0), (15807, 0, 0), (15087, 0, 0), (15065, 0, 0), (14798, 0, 0), (14860,
  0, 0), (15602, 0, 0), (15066, 0, 0), (14674, 0, 0), (14406, 0, 0)]

theorem chunk2551 : resEqT (outerT3 2 1 1 10 891874823 891828944666262356 891831500032787191
  20608836330 20608836367 gs2551)
    892284874 892239044275024887 892241599981126118 20609295986 20609296023 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
