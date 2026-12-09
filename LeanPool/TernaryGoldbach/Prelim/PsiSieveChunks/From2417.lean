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

/-- Prime counts and logarithm checkpoints from `836633268` through `837043138`. -/
def gs2417 : List (ℕ × ℕ × ℕ) := [(26832, 20544928450, 20544928455), (26248, 0, 0), (26274, 0, 0),
  (26120, 0, 0), (26266, 0, 0), (26460, 0, 0), (27482, 0, 0), (27660, 0, 0), (27892, 0, 0), (27438,
  0, 0), (27716, 0, 0), (28404, 0, 0), (27960, 0, 0), (28810, 0, 0), (28308, 0, 0)]

theorem chunk2417 : resEqT (outerT3 2 1 1 10 836633268 836606839710810872 836609315938379490
  20544896364 20544896398 gs2417)
    837043138 837015235697992265 837017712575534912 20545386149 20545386183 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
