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

/-- Prime counts and logarithm checkpoints from `915553665` through `915977217`. -/
def gs2609 : List (ℕ × ℕ × ℕ) := [(27322, 20635069378, 20635069383), (27838, 0, 0), (28291, 0, 0),
  (28436, 0, 0), (28622, 0, 0), (28230, 0, 0), (28189, 0, 0), (28312, 0, 0), (27817, 0, 0), (28457,
  0, 0), (28313, 0, 0), (28436, 0, 0), (28519, 0, 0), (28581, 0, 0), (28189, 0, 0)]

theorem chunk2609 : resEqT (outerT3 2 1 1 10 915553665 915520471320740099 915523049487613106
  20635039523 20635039556 gs2609)
    915977217 915945454399945554 915948033202244486 20635502034 20635502066 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
