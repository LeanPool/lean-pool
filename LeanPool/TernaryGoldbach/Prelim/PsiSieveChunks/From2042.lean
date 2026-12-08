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

/-- Prime counts and logarithm checkpoints from `682394623` through `682808138`. -/
def gs2042 : List (ℕ × ℕ × ℕ) := [(19121, 20341146692, 20341146697), (19345, 0, 0), (19468, 0, 0),
  (18796, 0, 0), (19202, 0, 0), (19691, 0, 0), (20139, 0, 0), (20261, 0, 0), (20260, 0, 0), (19936,
  0, 0), (19874, 0, 0), (19915, 0, 0), (19427, 0, 0), (19589, 0, 0), (19895, 0, 0), (20098, 0, 0),
  (19610, 0, 0), (20424, 0, 0), (20098, 0, 0), (19366, 0, 0), (19000, 0, 0)]

theorem chunk2042 : resEqT (outerT3 2 1 1 10 682394623 682361499399337701 682363751234551501
  20341118654 20341118695 gs2042)
    682808138 682774775748239825 682777028170176212 20341724447 20341724487 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
