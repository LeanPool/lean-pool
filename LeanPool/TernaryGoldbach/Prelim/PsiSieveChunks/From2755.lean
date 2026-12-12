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

/-- Prime counts and logarithm checkpoints from `975907095` through `976329887`. -/
def gs2755 : List (ℕ × ℕ × ℕ) := [(25067, 20698903633, 20698903638), (24757, 0, 0), (23639, 0, 0),
  (23990, 0, 0), (23764, 0, 0), (22935, 0, 0), (23556, 0, 0), (22997, 0, 0), (23101, 0, 0), (22770,
  0, 0), (23515, 0, 0), (23308, 0, 0), (23432, 0, 0), (23391, 0, 0), (23142, 0, 0), (23039, 0, 0),
  (22915, 0, 0), (23474, 0, 0)]

theorem chunk2755 : resEqT (outerT3 2 1 1 10 975907095 975869683556812499 975872339584451111
  20698877935 20698877966 gs2755)
    976329887 976291116895768310 976293773413876386 20699311070 20699311102 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
