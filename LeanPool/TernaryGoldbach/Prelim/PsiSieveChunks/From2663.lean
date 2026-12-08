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

/-- Prime counts and logarithm checkpoints from `937913297` through `938333108`. -/
def gs2663 : List (ℕ × ℕ × ℕ) := [(22973, 20659192560, 20659192565), (23201, 0, 0), (22809, 0, 0),
  (22850, 0, 0), (23159, 0, 0), (23181, 0, 0), (23284, 0, 0), (23201, 0, 0), (24007, 0, 0), (24131,
  0, 0), (23655, 0, 0), (23698, 0, 0), (23614, 0, 0), (23387, 0, 0), (23284, 0, 0), (23553, 0, 0),
  (22830, 0, 0), (22994, 0, 0)]

theorem chunk2663 : resEqT (outerT3 2 1 1 10 937913297 937875020105920152 937877629102814840
  20659168050 20659168086 gs2663)
    938333108 938295128581411278 938297738084289992 20659615556 20659615585 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
