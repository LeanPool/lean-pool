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

/-- Prime counts and logarithm checkpoints from `910992453` through `911411198`. -/
def gs2598 : List (ℕ × ℕ × ℕ) := [(23168, 20630070600, 20630070605), (23828, 0, 0), (23746, 0, 0),
  (23602, 0, 0), (23519, 0, 0), (23127, 0, 0), (22962, 0, 0), (23912, 0, 0), (23189, 0, 0), (22838,
  0, 0), (23210, 0, 0), (23395, 0, 0), (23417, 0, 0), (23251, 0, 0), (23045, 0, 0), (22426, 0, 0),
  (23292, 0, 0), (22818, 0, 0)]

theorem chunk2598 : resEqT (outerT3 2 1 1 10 910992453 910955256011028613 910957827868919076
  20630045154 20630045189 gs2598)
    911411198 911374421680527378 911376994057572535 20630504705 20630504741 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
