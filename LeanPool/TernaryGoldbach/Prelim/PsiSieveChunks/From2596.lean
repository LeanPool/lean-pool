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

/-- Prime counts and logarithm checkpoints from `910155154` through `910573159`. -/
def gs2596 : List (ℕ × ℕ × ℕ) := [(22590, 20629150459, 20629150464), (22837, 0, 0), (22693, 0, 0),
  (22569, 0, 0), (22507, 0, 0), (21826, 0, 0), (22033, 0, 0), (21538, 0, 0), (21517, 0, 0), (21001,
  0, 0), (20733, 0, 0), (21435, 0, 0), (22095, 0, 0), (21517, 0, 0), (21950, 0, 0), (22240, 0, 0),
  (22466, 0, 0), (22549, 0, 0), (21909, 0, 0)]

theorem chunk2596 : resEqT (outerT3 2 1 1 10 910155154 910117406481807636 910119977355679484
  20629125625 20629125659 gs2596)
    910573159 910534758728985256 910537330092417955 20629584788 20629584823 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
