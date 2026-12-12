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

/-- Prime counts and logarithm checkpoints from `962168711` through `962583601`. -/
def gs2722 : List (ℕ × ℕ × ℕ) := [(27801, 20684729260, 20684729265), (27553, 0, 0), (26974, 0, 0),
  (26705, 0, 0), (26705, 0, 0), (27139, 0, 0), (27140, 0, 0), (26146, 0, 0), (26622, 0, 0), (28050,
  0, 0), (28319, 0, 0), (28153, 0, 0), (28856, 0, 0), (29333, 0, 0), (29394, 0, 0)]

theorem chunk2722 : resEqT (outerT3 2 1 1 10 962168711 962134475117067083 962137111259227557
  20684700352 20684700384 gs2722)
    962583601 962550572610661190 962553209331965052 20685131463 20685131494 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
