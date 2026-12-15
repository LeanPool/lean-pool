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

/-- Prime counts and logarithm checkpoints from `986676593` through `987086333`. -/
def gs2781 : List (ℕ × ℕ × ℕ) := [(28787, 20709882050, 20709882055), (29368, 0, 0), (29140, 0, 0),
  (29554, 0, 0), (30092, 0, 0), (30175, 0, 0), (30072, 0, 0), (30196, 0, 0), (28768, 0, 0), (28974,
  0, 0), (28022, 0, 0), (28270, 0, 0), (29037, 0, 0), (29285, 0, 0)]

theorem chunk2781 : resEqT (outerT3 2 1 1 10 986676593 986642557998622146 986645227038267069
  20709852860 20709852891 gs2781)
    987086333 987053217492456709 987055887120696958 20710268048 20710268078 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
