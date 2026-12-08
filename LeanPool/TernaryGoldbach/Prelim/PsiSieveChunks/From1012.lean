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

/-- Prime counts and logarithm checkpoints from `262555296` through `262955886`. -/
def gs1012 : List (ℕ × ℕ × ℕ) := [(11166, 19386014794, 19386014799), (10686, 0, 0), (10324, 0, 0),
  (10530, 0, 0), (10710, 0, 0), (10716, 0, 0), (11210, 0, 0), (10780, 0, 0), (10478, 0, 0), (10842,
  0, 0), (10852, 0, 0), (10746, 0, 0), (11246, 0, 0), (11374, 0, 0), (10962, 0, 0), (11388, 0, 0),
  (11442, 0, 0), (11544, 0, 0), (11844, 0, 0), (11790, 0, 0), (11634, 0, 0), (11940, 0, 0), (12402,
  0, 0), (12200, 0, 0), (11728, 0, 0), (11276, 0, 0), (10896, 0, 0), (11148, 0, 0), (11316, 0, 0),
  (10944, 0, 0), (11058, 0, 0), (10908, 0, 0), (10660, 0, 0), (10676, 0, 0), (10720, 0, 0), (10454,
  0, 0)]

theorem chunk1012 : resEqT (outerT3 2 1 1 10 262555296 262544388636935236 262545813454158433
  19385972214 19385972319 gs1012)
    262955886 262945616089647098 262947041785827959 19387496792 19387496892 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
