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

/-- Prime counts and logarithm checkpoints from `545813716` through `546218671`. -/
def gs1709 : List (ℕ × ℕ × ℕ) := [(11609, 20117809562, 20117809567), (11186, 0, 0), (11045, 0, 0),
  (11367, 0, 0), (11226, 0, 0), (11388, 0, 0), (11065, 0, 0), (11065, 0, 0), (11468, 0, 0), (11508,
  0, 0), (11870, 0, 0), (11669, 0, 0), (11930, 0, 0), (11991, 0, 0), (11870, 0, 0), (11931, 0, 0),
  (12635, 0, 0), (12493, 0, 0), (12756, 0, 0), (12494, 0, 0), (11971, 0, 0), (11971, 0, 0), (12514,
  0, 0), (12655, 0, 0), (12976, 0, 0), (13098, 0, 0), (12937, 0, 0), (12152, 0, 0), (11850, 0, 0),
  (11790, 0, 0), (11850, 0, 0), (11528, 0, 0), (11790, 0, 0), (11307, 0, 0)]

theorem chunk1709 : resEqT (outerT3 2 1 1 10 545813716 545778600069516060 545780619872346045
  20117788270 20117788321 gs1709)
    546218671 546182833997067311 546184854239685507 20118529921 20118529976 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
