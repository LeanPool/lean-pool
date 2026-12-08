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

/-- Prime counts and logarithm checkpoints from `673764876` through `674181288`. -/
def gs2021 : List (ℕ × ℕ × ℕ) := [(22054, 20328424489, 20328424494), (21866, 0, 0), (21810, 0, 0),
  (23394, 0, 0), (22870, 0, 0), (22920, 0, 0), (23516, 0, 0), (23514, 0, 0), (23062, 0, 0), (23348,
  0, 0), (23460, 0, 0), (23358, 0, 0), (23700, 0, 0), (23662, 0, 0), (23850, 0, 0), (23210, 0, 0),
  (23478, 0, 0), (23340, 0, 0)]

theorem chunk2021 : resEqT (outerT3 2 1 1 10 673764876 673742737102858348 673744974237455939
  20328391739 20328391781 gs2021)
    674181288 674158296058039522 674160533895138801 20329009584 20329009628 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
