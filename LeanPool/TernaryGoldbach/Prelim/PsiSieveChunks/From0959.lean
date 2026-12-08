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

/-- Prime counts and logarithm checkpoints from `240978700` through `241384882`. -/
def gs959 : List (ℕ × ℕ × ℕ) := [(11936, 19300268633, 19300268638), (12142, 0, 0), (12102, 0, 0),
  (13098, 0, 0), (13050, 0, 0), (13052, 0, 0), (13056, 0, 0), (12946, 0, 0), (13038, 0, 0), (13112,
  0, 0), (13050, 0, 0), (12526, 0, 0), (12554, 0, 0), (12444, 0, 0), (12766, 0, 0), (12428, 0, 0),
  (11950, 0, 0), (12216, 0, 0), (12116, 0, 0), (12258, 0, 0), (12558, 0, 0), (12490, 0, 0), (12960,
  0, 0), (12824, 0, 0), (12880, 0, 0), (12836, 0, 0), (12378, 0, 0), (12522, 0, 0), (13008, 0, 0),
  (13482, 0, 0), (13048, 0, 0), (13356, 0, 0)]

theorem chunk959 : resEqT (outerT3 2 1 1 10 240978700 240966745825439293 240968106144987832
  19300219046 19300219166 gs959)
    241384882 241371700835820455 241373062261697530 19301903177 19301903298 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
