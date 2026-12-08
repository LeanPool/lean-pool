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

/-- Prime counts and logarithm checkpoints from `961743818` through `962168711`. -/
def gs2721 : List (ℕ × ℕ × ℕ) := [(29476, 20684289317, 20684289322), (29104, 0, 0), (29042, 0, 0),
  (28876, 0, 0), (28897, 0, 0), (28773, 0, 0), (27759, 0, 0), (27760, 0, 0), (28235, 0, 0), (27987,
  0, 0), (27884, 0, 0), (27780, 0, 0), (28008, 0, 0), (27656, 0, 0), (27656, 0, 0)]

theorem chunk2721 : resEqT (outerT3 2 1 1 10 961743818 961711270959687965 961713906498789843
  20684258655 20684258687 gs2721)
    962168711 962134475117067083 962137111259227557 20684700352 20684700384 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
