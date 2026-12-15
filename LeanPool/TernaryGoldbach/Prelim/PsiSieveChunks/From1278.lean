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

/-- Prime counts and logarithm checkpoints from `371000221` through `371368660`. -/
def gs1278 : List (ℕ × ℕ × ℕ) := [(8485, 19731736084, 19731736089), (8308, 0, 0), (8465, 0, 0),
  (8051, 0, 0), (8169, 0, 0), (8367, 0, 0), (8505, 0, 0), (8525, 0, 0), (8879, 0, 0), (9097, 0, 0),
  (9077, 0, 0), (9472, 0, 0), (9275, 0, 0), (9215, 0, 0), (9196, 0, 0), (9175, 0, 0), (9591, 0, 0),
  (9432, 0, 0), (9768, 0, 0), (9669, 0, 0), (9650, 0, 0), (9235, 0, 0), (8998, 0, 0), (9374, 0, 0),
  (9373, 0, 0), (9630, 0, 0), (9452, 0, 0), (9433, 0, 0), (9570, 0, 0), (9907, 0, 0), (9807, 0, 0),
  (9571, 0, 0), (9156, 0, 0), (9078, 0, 0), (9373, 0, 0), (9235, 0, 0), (9650, 0, 0), (9670, 0, 0),
  (9768, 0, 0), (9788, 0, 0)]

theorem chunk1278 : resEqT (outerT3 2 1 1 10 371000221 370970183955859250 370971869931209703
  19731713179 19731713251 gs1278)
    371368660 371339689068364041 371341375510234580 19732705787 19732705854 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
