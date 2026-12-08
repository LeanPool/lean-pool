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

/-- Prime counts and logarithm checkpoints from `544600410` through `545003228`. -/
def gs1706 : List (ℕ × ℕ × ℕ) := [(9957, 20115581172, 20115581177), (9897, 0, 0), (9797, 0, 0),
  (9415, 0, 0), (9555, 0, 0), (9555, 0, 0), (9817, 0, 0), (9877, 0, 0), (9938, 0, 0), (10380, 0, 0),
  (10481, 0, 0), (9676, 0, 0), (9555, 0, 0), (10018, 0, 0), (10179, 0, 0), (10260, 0, 0), (10501, 0,
  0), (10702, 0, 0), (10320, 0, 0), (10461, 0, 0), (10581, 0, 0), (10662, 0, 0), (10420, 0, 0),
  (10280, 0, 0), (10622, 0, 0), (11044, 0, 0), (10622, 0, 0), (11064, 0, 0), (11205, 0, 0), (10561,
  0, 0), (10642, 0, 0), (10924, 0, 0), (11165, 0, 0), (10964, 0, 0), (10400, 0, 0), (10220, 0, 0),
  (10621, 0, 0), (10200, 0, 0), (10280, 0, 0)]

theorem chunk1706 : resEqT (outerT3 2 1 1 10 544600410 544563694305227291 544565712878954342
  20115562864 20115562922 gs1706)
    545003228 544967280070470709 544969299025733846 20116302250 20116302303 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
