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

/-- Prime counts and logarithm checkpoints from `794780845` through `795189608`. -/
def gs2316 : List (ℕ × ℕ × ℕ) := [(24285, 20493607521, 20493607526), (23159, 0, 0), (22851, 0, 0),
  (22524, 0, 0), (22154, 0, 0), (21130, 0, 0), (21089, 0, 0), (21642, 0, 0), (21560, 0, 0), (22073,
  0, 0), (22134, 0, 0), (22277, 0, 0), (22319, 0, 0), (23979, 0, 0), (23855, 0, 0), (24348, 0, 0),
  (23999, 0, 0), (23385, 0, 0)]

theorem chunk2316 : resEqT (outerT3 2 1 1 10 794780845 794748747228008854 794751157302194879
  20493576949 20493576984 gs2316)
    795189608 795156430810423493 795158841454162799 20494091128 20494091162 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
