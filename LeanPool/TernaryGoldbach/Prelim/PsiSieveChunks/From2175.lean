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

/-- Prime counts and logarithm checkpoints from `737254533` through `737662636`. -/
def gs2175 : List (ℕ × ℕ × ℕ) := [(22563, 20418474355, 20418474360), (23666, 0, 0), (23748, 0, 0),
  (23421, 0, 0), (23237, 0, 0), (22951, 0, 0), (22686, 0, 0), (22849, 0, 0), (22707, 0, 0), (23155,
  0, 0), (23095, 0, 0), (22747, 0, 0), (22237, 0, 0), (21604, 0, 0), (22176, 0, 0), (21930, 0, 0),
  (21604, 0, 0), (21727, 0, 0)]

theorem chunk2175 : resEqT (outerT3 2 1 1 10 737254533 737222791920941388 737225133265077565
  20418443735 20418443774 gs2175)
    737662636 737629757114077016 737632099071865891 20418997126 20418997165 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
