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

/-- Prime counts and logarithm checkpoints from `691033480` through `691449826`. -/
def gs2063 : List (ℕ × ℕ × ℕ) := [(21486, 20353729922, 20353729927), (21116, 0, 0), (20866, 0, 0),
  (21350, 0, 0), (21708, 0, 0), (21612, 0, 0), (21438, 0, 0), (21136, 0, 0), (20498, 0, 0), (20410,
  0, 0), (20576, 0, 0), (20764, 0, 0), (20690, 0, 0), (20518, 0, 0), (20648, 0, 0), (20250, 0, 0),
  (20334, 0, 0), (20206, 0, 0), (20066, 0, 0), (20674, 0, 0)]

theorem chunk2063 : resEqT (outerT3 2 1 1 10 691033480 691011446155674278 691013712092063014
  20353698812 20353698853 gs2063)
    691449826 691429496632719537 691431763188475783 20354301128 20354301170 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
