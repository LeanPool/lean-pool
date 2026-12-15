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

/-- Prime counts and logarithm checkpoints from `712831666` through `713244792`. -/
def gs2116 : List (ℕ × ℕ × ℕ) := [(22866, 20384787933, 20384787938), (23228, 0, 0), (22932, 0, 0),
  (22906, 0, 0), (22332, 0, 0), (22212, 0, 0), (21984, 0, 0), (21716, 0, 0), (21966, 0, 0), (21840,
  0, 0), (21178, 0, 0), (21252, 0, 0), (21518, 0, 0), (21354, 0, 0), (20538, 0, 0), (20262, 0, 0),
  (21066, 0, 0), (20592, 0, 0), (21384, 0, 0)]

theorem chunk2116 : resEqT (outerT3 2 1 1 10 712831666 712809273194446566 712811574329399315
  20384755837 20384755878 gs2116)
    713244792 713223762008148334 713226063764422321 20385335227 20385335268 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
