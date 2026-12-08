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

/-- Prime counts and logarithm checkpoints from `836212680` through `836633268`. -/
def gs2416 : List (ℕ × ℕ × ℕ) := [(27396, 20544426300, 20544426305), (27354, 0, 0), (26952, 0, 0),
  (27790, 0, 0), (28626, 0, 0), (28958, 0, 0), (28870, 0, 0), (28626, 0, 0), (29016, 0, 0), (28550,
  0, 0), (28164, 0, 0), (28080, 0, 0), (27934, 0, 0), (27446, 0, 0), (26826, 0, 0)]

theorem chunk2416 : resEqT (outerT3 2 1 1 10 836212680 836186024064071798 836188499604271647
  20544393525 20544393558 gs2416)
    836633268 836606839710810872 836609315938379490 20544896364 20544896398 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
