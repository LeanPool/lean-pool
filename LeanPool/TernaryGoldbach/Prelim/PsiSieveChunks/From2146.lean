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

/-- Prime counts and logarithm checkpoints from `725253520` through `725663328`. -/
def gs2146 : List (ℕ × ℕ × ℕ) := [(24156, 20402065138, 20402065143), (24426, 0, 0), (24020, 0, 0),
  (24378, 0, 0), (24312, 0, 0), (24544, 0, 0), (24242, 0, 0), (24610, 0, 0), (25052, 0, 0), (24628,
  0, 0), (24210, 0, 0), (24054, 0, 0), (23910, 0, 0), (23826, 0, 0), (22958, 0, 0), (23140, 0, 0),
  (23342, 0, 0)]

theorem chunk2146 : resEqT (outerT3 2 1 1 10 725253520 725230222476261141 725232544641560381
  20402031815 20402031856 gs2146)
    725663328 725640349481437244 725642672315394353 20402596711 20402596751 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
