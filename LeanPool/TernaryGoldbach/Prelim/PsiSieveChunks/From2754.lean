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

/-- Prime counts and logarithm checkpoints from `975503541` through `975907095`. -/
def gs2754 : List (ℕ × ℕ × ℕ) := [(25792, 20698490785, 20698490790), (25584, 0, 0), (25646, 0, 0),
  (25419, 0, 0), (25087, 0, 0), (24798, 0, 0), (24777, 0, 0), (25129, 0, 0), (25418, 0, 0), (25398,
  0, 0), (25088, 0, 0), (24757, 0, 0), (25563, 0, 0), (25171, 0, 0), (25067, 0, 0), (24860, 0, 0)]

theorem chunk2754 : resEqT (outerT3 2 1 1 10 975503541 975466866964502232 975469522488689011
  20698464333 20698464364 gs2754)
    975907095 975869683556812499 975872339584451111 20698877935 20698877966 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
