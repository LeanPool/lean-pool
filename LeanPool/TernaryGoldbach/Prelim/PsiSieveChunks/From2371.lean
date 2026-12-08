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

/-- Prime counts and logarithm checkpoints from `817486036` through `817904046`. -/
def gs2371 : List (ℕ × ℕ × ℕ) := [(23694, 20521773360, 20521773365), (23772, 0, 0), (23166, 0, 0),
  (23438, 0, 0), (23854, 0, 0), (23406, 0, 0), (24150, 0, 0), (23784, 0, 0), (23058, 0, 0), (21980,
  0, 0), (22534, 0, 0), (22268, 0, 0), (22548, 0, 0), (23124, 0, 0), (23128, 0, 0), (23256, 0, 0),
  (23456, 0, 0), (23394, 0, 0)]

theorem chunk2371 : resEqT (outerT3 2 1 1 10 817486036 817462674326730332 817465119919216130
  20521744363 20521744399 gs2371)
    817904046 817881056042589711 817883502214743218 20522255566 20522255604 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
