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

/-- Prime counts and logarithm checkpoints from `911411198` through `911815222`. -/
def gs2599 : List (ℕ × ℕ × ℕ) := [(23602, 20630530617, 20630530622), (24098, 0, 0), (23911, 0, 0),
  (23602, 0, 0), (23582, 0, 0), (24097, 0, 0), (23809, 0, 0), (23519, 0, 0), (23995, 0, 0), (23540,
  0, 0), (23066, 0, 0), (23417, 0, 0), (24139, 0, 0), (23458, 0, 0), (24242, 0, 0), (24304, 0, 0),
  (23643, 0, 0)]

theorem chunk2599 : resEqT (outerT3 2 1 1 10 911411198 911374421680527378 911376994057572535
  20630504705 20630504741 gs2599)
    911815222 911779072493968237 911781645382722296 20630947905 20630947937 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
