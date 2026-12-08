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

/-- Prime counts and logarithm checkpoints from `543788200` through `544197365`. -/
def gs1704 : List (ℕ × ℕ × ℕ) := [(11506, 20114091547, 20114091552), (11184, 0, 0), (11143, 0, 0),
  (11104, 0, 0), (10399, 0, 0), (10500, 0, 0), (10359, 0, 0), (10943, 0, 0), (10621, 0, 0), (11103,
  0, 0), (11647, 0, 0), (11848, 0, 0), (11626, 0, 0), (10641, 0, 0), (11225, 0, 0), (11304, 0, 0),
  (11225, 0, 0), (11445, 0, 0), (11184, 0, 0), (11386, 0, 0), (11666, 0, 0), (11345, 0, 0), (11768,
  0, 0), (12009, 0, 0), (11868, 0, 0), (12170, 0, 0), (12009, 0, 0), (11345, 0, 0), (11003, 0, 0),
  (11224, 0, 0), (11567, 0, 0), (11969, 0, 0), (11385, 0, 0), (11848, 0, 0), (11828, 0, 0), (11768,
  0, 0)]

theorem chunk1704 : resEqT (outerT3 2 1 1 10 543788200 543753067617908535 543755085373630657
  20114070364 20114070418 gs1704)
    544197365 544162798695215161 544164816877682409 20114822513 20114822571 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
