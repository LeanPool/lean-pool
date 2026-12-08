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

/-- Prime counts and logarithm checkpoints from `705474988` through `705881772`. -/
def gs2098 : List (ℕ × ℕ × ℕ) := [(23628, 20374415365, 20374415370), (23756, 0, 0), (23638, 0, 0),
  (22590, 0, 0), (22590, 0, 0), (22572, 0, 0), (22206, 0, 0), (21684, 0, 0), (21704, 0, 0), (21582,
  0, 0), (21432, 0, 0), (21588, 0, 0), (22434, 0, 0), (22984, 0, 0), (22232, 0, 0), (22752, 0, 0),
  (23602, 0, 0), (23810, 0, 0)]

theorem chunk2098 : resEqT (outerT3 2 1 1 10 705474988 705451232877272610 705453522343337299
  20374381856 20374381896 gs2098)
    705881772 705858318428295053 705860608535330049 20374958299 20374958339 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
