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

/-- Prime counts and logarithm checkpoints from `701359480` through `701776972`. -/
def gs2088 : List (ℕ × ℕ × ℕ) := [(23130, 20368564100, 20368564105), (23000, 0, 0), (22762, 0, 0),
  (22826, 0, 0), (23712, 0, 0), (24022, 0, 0), (23858, 0, 0), (23436, 0, 0), (23800, 0, 0), (23240,
  0, 0), (22974, 0, 0), (23092, 0, 0), (23108, 0, 0), (23160, 0, 0), (22732, 0, 0), (22526, 0, 0),
  (23094, 0, 0), (23020, 0, 0)]

theorem chunk2088 : resEqT (outerT3 2 1 1 10 701359480 701336466475447738 701338749358820181
  20368531105 20368531146 gs2088)
    701776972 701754312288373986 701756595850546759 20369126188 20369126230 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
