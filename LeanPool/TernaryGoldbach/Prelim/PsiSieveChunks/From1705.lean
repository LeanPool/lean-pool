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

/-- Prime counts and logarithm checkpoints from `544197365` through `544600410`. -/
def gs1705 : List (ℕ × ℕ × ℕ) := [(12089, 20114844754, 20114844759), (12130, 0, 0), (11989, 0, 0),
  (12271, 0, 0), (11888, 0, 0), (11929, 0, 0), (11405, 0, 0), (11386, 0, 0), (11164, 0, 0), (11386,
  0, 0), (11426, 0, 0), (11083, 0, 0), (11145, 0, 0), (11144, 0, 0), (10661, 0, 0), (10541, 0, 0),
  (10762, 0, 0), (10581, 0, 0), (10440, 0, 0), (9696, 0, 0), (9737, 0, 0), (9494, 0, 0), (9254, 0,
  0), (9575, 0, 0), (9475, 0, 0), (9998, 0, 0), (10379, 0, 0), (10059, 0, 0), (10017, 0, 0), (9717,
  0, 0), (9696, 0, 0), (10259, 0, 0), (9958, 0, 0), (10017, 0, 0), (10159, 0, 0), (9918, 0, 0),
  (9977, 0, 0), (10240, 0, 0)]

theorem chunk1705 : resEqT (outerT3 2 1 1 10 544197365 544162798695215161 544164816877682409
  20114822513 20114822571 gs1705)
    544600410 544563694305227291 544565712878954342 20115562864 20115562922 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
