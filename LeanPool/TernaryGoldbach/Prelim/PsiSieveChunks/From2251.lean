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

/-- Prime counts and logarithm checkpoints from `768196548` through `768599784`. -/
def gs2251 : List (ℕ × ℕ × ℕ) := [(11703, 20459571412, 20459571417), (10885, 0, 0), (10721, 0, 0),
  (10210, 0, 0), (10046, 0, 0), (10251, 0, 0), (10434, 0, 0), (10067, 0, 0), (9760, 0, 0), (9698, 0,
  0), (10005, 0, 0), (9841, 0, 0), (9780, 0, 0), (9862, 0, 0), (9760, 0, 0), (9842, 0, 0), (10721,
  0, 0), (10742, 0, 0), (11089, 0, 0), (11172, 0, 0), (10966, 0, 0), (10681, 0, 0), (10721, 0, 0),
  (11008, 0, 0), (11540, 0, 0), (11417, 0, 0), (11458, 0, 0), (11580, 0, 0), (11356, 0, 0), (11213,
  0, 0), (11724, 0, 0), (11928, 0, 0), (12215, 0, 0), (12379, 0, 0), (11970, 0, 0), (12133, 0, 0),
  (12358, 0, 0)]

theorem chunk2251 : resEqT (outerT3 2 1 1 10 768196548 768152818905594790 768155198723675369
  20459556155 20459556202 gs2251)
    768599784 768556777451080597 768559157551253857 20460080933 20460080980 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
