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

/-- Prime counts and logarithm checkpoints from `958387256` through `958804487`. -/
def gs2713 : List (ℕ × ℕ × ℕ) := [(23122, 20680786611, 20680786616), (22998, 0, 0), (23225, 0, 0),
  (23825, 0, 0), (24032, 0, 0), (24880, 0, 0), (25086, 0, 0), (24777, 0, 0), (24528, 0, 0), (24632,
  0, 0), (24632, 0, 0), (25397, 0, 0), (24942, 0, 0), (24777, 0, 0), (24984, 0, 0), (25831, 0, 0),
  (25563, 0, 0)]

theorem chunk2713 : resEqT (outerT3 2 1 1 10 958387256 958348462693707383 958351093499497418
  20680762472 20680762502 gs2713)
    958804487 958767583165609124 958770214491080316 20681197725 20681197758 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
