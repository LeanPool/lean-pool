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

/-- Prime counts and logarithm checkpoints from `778363640` through `778775058`. -/
def gs2276 : List (ℕ × ℕ × ℕ) := [(14495, 20472722996, 20472723001), (14495, 0, 0), (14803, 0, 0),
  (14966, 0, 0), (15089, 0, 0), (14925, 0, 0), (14966, 0, 0), (14679, 0, 0), (13963, 0, 0), (13636,
  0, 0), (13676, 0, 0), (13738, 0, 0), (13431, 0, 0), (13594, 0, 0), (13800, 0, 0), (13594, 0, 0),
  (13677, 0, 0), (13389, 0, 0), (12858, 0, 0), (12468, 0, 0), (12653, 0, 0), (12469, 0, 0), (12448,
  0, 0), (12776, 0, 0), (13328, 0, 0), (13533, 0, 0), (13247, 0, 0), (13349, 0, 0), (13594, 0, 0),
  (13779, 0, 0)]

theorem chunk2276 : resEqT (outerT3 2 1 1 10 778363640 778322337185144092 778324726841940966
  20472704355 20472704399 gs2276)
    778775058 778732860982474222 778735250994050539 20473232780 20473232828 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
