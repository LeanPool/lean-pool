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

/-- Prime counts and logarithm checkpoints from `262955886` through `263366538`. -/
def gs1013 : List (ℕ × ℕ × ℕ) := [(10524, 19387536861, 19387536866), (10558, 0, 0), (10242, 0, 0),
  (10572, 0, 0), (10878, 0, 0), (10512, 0, 0), (10778, 0, 0), (11148, 0, 0), (11452, 0, 0), (11658,
  0, 0), (11504, 0, 0), (10918, 0, 0), (10740, 0, 0), (11036, 0, 0), (11392, 0, 0), (11312, 0, 0),
  (11182, 0, 0), (11306, 0, 0), (11194, 0, 0), (11060, 0, 0), (10726, 0, 0), (10658, 0, 0), (10684,
  0, 0), (10478, 0, 0), (10362, 0, 0), (9982, 0, 0), (10328, 0, 0), (10686, 0, 0), (10674, 0, 0),
  (11178, 0, 0), (11662, 0, 0), (12336, 0, 0), (12594, 0, 0), (12402, 0, 0), (11978, 0, 0), (11800,
  0, 0), (12158, 0, 0)]

theorem chunk1013 : resEqT (outerT3 2 1 1 10 262955886 262945616089647098 262947041785827959
  19387496792 19387496892 gs1013)
    263366538 263354572559788240 263355999149205147 19389057248 19389057352 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
