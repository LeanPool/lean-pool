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

/-- Prime counts and logarithm checkpoints from `793961505` through `794375207`. -/
def gs2314 : List (ℕ × ℕ × ℕ) := [(26416, 20492578804, 20492578809), (25801, 0, 0), (25780, 0, 0),
  (25863, 0, 0), (25924, 0, 0), (25924, 0, 0), (25986, 0, 0), (26682, 0, 0), (25802, 0, 0), (25022,
  0, 0), (25187, 0, 0), (25699, 0, 0), (25678, 0, 0), (25904, 0, 0), (26007, 0, 0), (26027, 0, 0)]

theorem chunk2314 : resEqT (outerT3 2 1 1 10 793961505 793931566569461266 793933975356832735
  20492545518 20492545555 gs2314)
    794375207 794345500446274276 794347909891745906 20493066445 20493066480 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
