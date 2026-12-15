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

/-- Prime counts and logarithm checkpoints from `980446260` through `980866372`. -/
def gs2766 : List (ℕ × ℕ × ℕ) := [(23064, 20703541915, 20703541920), (23023, 0, 0), (22796, 0, 0),
  (22650, 0, 0), (23065, 0, 0), (23375, 0, 0), (22361, 0, 0), (22671, 0, 0), (22071, 0, 0), (22195,
  0, 0), (21677, 0, 0), (22030, 0, 0), (22257, 0, 0), (21326, 0, 0), (20890, 0, 0), (20622, 0, 0),
  (20994, 0, 0), (21678, 0, 0), (21367, 0, 0)]

theorem chunk2766 : resEqT (outerT3 2 1 1 10 980446260 980406700727644045 980409362155273640
  20703518377 20703518409 gs2766)
    980866372 980824812379285188 980827474263087806 20703946778 20703946807 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
