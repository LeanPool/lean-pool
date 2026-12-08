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

/-- Prime counts and logarithm checkpoints from `787779712` through `788186578`. -/
def gs2299 : List (ℕ × ℕ × ℕ) := [(19440, 20484753730, 20484753735), (19523, 0, 0), (19646, 0, 0),
  (19809, 0, 0), (19605, 0, 0), (19645, 0, 0), (19789, 0, 0), (19585, 0, 0), (19932, 0, 0), (19339,
  0, 0), (19051, 0, 0), (19032, 0, 0), (18765, 0, 0), (18396, 0, 0), (18806, 0, 0), (18990, 0, 0),
  (19134, 0, 0), (18785, 0, 0), (19708, 0, 0), (19973, 0, 0), (19913, 0, 0)]

theorem chunk2299 : resEqT (outerT3 2 1 1 10 787779712 787743018063999625 787745417764191682
  20484729037 20484729075 gs2299)
    788186578 788149767726576775 788152167915585028 20485245376 20485245413 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
