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

/-- Prime counts and logarithm checkpoints from `882447253` through `882851922`. -/
def gs2528 : List (ℕ × ℕ × ℕ) := [(22741, 20598235343, 20598235348), (23297, 0, 0), (23154, 0, 0),
  (23153, 0, 0), (22412, 0, 0), (22823, 0, 0), (22721, 0, 0), (23545, 0, 0), (23709, 0, 0), (23669,
  0, 0), (24059, 0, 0), (24390, 0, 0), (24616, 0, 0), (24616, 0, 0), (25357, 0, 0), (25214, 0, 0),
  (25193, 0, 0)]

theorem chunk2528 : resEqT (outerT3 2 1 1 10 882447253 882410582513200853 882413127070651159
  20598209559 20598209591 gs2528)
    882851922 882817483806002531 882820028897263833 20598668031 20598668062 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
