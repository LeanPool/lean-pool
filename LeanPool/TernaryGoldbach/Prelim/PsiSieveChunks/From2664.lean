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

/-- Prime counts and logarithm checkpoints from `938333108` through `938754355`. -/
def gs2664 : List (ℕ × ℕ × ℕ) := [(23285, 20659640382, 20659640387), (23408, 0, 0), (23139, 0, 0),
  (22747, 0, 0), (22995, 0, 0), (22933, 0, 0), (23987, 0, 0), (23615, 0, 0), (24297, 0, 0), (23697,
  0, 0), (23326, 0, 0), (23346, 0, 0), (23223, 0, 0), (23470, 0, 0), (23574, 0, 0), (23037, 0, 0),
  (23759, 0, 0), (23409, 0, 0)]

theorem chunk2664 : resEqT (outerT3 2 1 1 10 938333108 938295128581411278 938297738084289992
  20659615556 20659615585 gs2664)
    938754355 938717250183817893 938719860196587496 20660064383 20660064415 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
