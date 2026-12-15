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

/-- Prime counts and logarithm checkpoints from `730604591` through `731023331`. -/
def gs2159 : List (ℕ × ℕ × ℕ) := [(22451, 20409413683, 20409413688), (22227, 0, 0), (21921, 0, 0),
  (22390, 0, 0), (23186, 0, 0), (22308, 0, 0), (22084, 0, 0), (22186, 0, 0), (23247, 0, 0), (23697,
  0, 0), (23655, 0, 0), (24024, 0, 0), (24472, 0, 0), (24145, 0, 0), (23860, 0, 0), (23615, 0, 0),
  (24615, 0, 0), (24657, 0, 0)]

theorem chunk2159 : resEqT (outerT3 2 1 1 10 730604591 730572983536748403 730575314485748266
  20409382937 20409382974 gs2159)
    731023331 730993728547174249 730996060153741606 20409955916 20409955956 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
