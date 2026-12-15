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

/-- Prime counts and logarithm checkpoints from `766665417` through `767003248`. -/
def gs2247 : List (ℕ × ℕ × ℕ) := [(8306, 20457571873, 20457571878), (8265, 0, 0), (8490, 0, 0),
  (8326, 0, 0), (8818, 0, 0), (8490, 0, 0), (8347, 0, 0), (8225, 0, 0), (8244, 0, 0), (8511, 0, 0),
  (8429, 0, 0), (8326, 0, 0), (8306, 0, 0), (8368, 0, 0), (8163, 0, 0), (7815, 0, 0), (7733, 0, 0),
  (8061, 0, 0), (8367, 0, 0), (8429, 0, 0), (8572, 0, 0), (8900, 0, 0), (8552, 0, 0), (8981, 0, 0),
  (9022, 0, 0), (9043, 0, 0), (8756, 0, 0), (8429, 0, 0), (8368, 0, 0), (8388, 0, 0), (8204, 0, 0),
  (8142, 0, 0), (8654, 0, 0), (8531, 0, 0), (8552, 0, 0), (8531, 0, 0), (8716, 0, 0), (8633, 0, 0),
  (8429, 0, 0), (8409, 0, 0)]

theorem chunk2247 : resEqT (outerT3 2 1 1 10 766665417 766618345651253234 766620724484060943
  20457561018 20457561065 gs2247)
    767003248 766956451311901732 766958830327306825 20458001573 20458001621 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
