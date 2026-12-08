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

/-- Prime counts and logarithm checkpoints from `847357602` through `847783162`. -/
def gs2443 : List (ℕ × ℕ × ℕ) := [(28840, 20557667394, 20557667399), (28638, 0, 0), (27948, 0, 0),
  (28770, 0, 0), (28520, 0, 0), (28750, 0, 0), (28608, 0, 0), (28196, 0, 0), (28056, 0, 0), (28024,
  0, 0), (27416, 0, 0), (28234, 0, 0), (28436, 0, 0), (28188, 0, 0), (28936, 0, 0)]

theorem chunk2443 : resEqT (outerT3 2 1 1 10 847357602 847329644597057316 847332136575310246
  20557633344 20557633378 gs2443)
    847783162 847754637388384705 847757130059070574 20558135439 20558135474 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
