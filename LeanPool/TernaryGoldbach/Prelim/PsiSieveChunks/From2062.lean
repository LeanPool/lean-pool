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

/-- Prime counts and logarithm checkpoints from `690614892` through `691033480`. -/
def gs2062 : List (ℕ × ℕ × ℕ) := [(22476, 20353125448, 20353125453), (22488, 0, 0), (22782, 0, 0),
  (22044, 0, 0), (22378, 0, 0), (21912, 0, 0), (22118, 0, 0), (22092, 0, 0), (22158, 0, 0), (22306,
  0, 0), (22442, 0, 0), (22164, 0, 0), (21430, 0, 0), (21320, 0, 0), (21564, 0, 0), (21742, 0, 0),
  (21428, 0, 0), (21354, 0, 0), (22390, 0, 0)]

theorem chunk2062 : resEqT (outerT3 2 1 1 10 690614892 690592919613525967 690595184893530239
  20353092887 20353092927 gs2062)
    691033480 691011446155674278 691013712092063014 20353698812 20353698853 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
