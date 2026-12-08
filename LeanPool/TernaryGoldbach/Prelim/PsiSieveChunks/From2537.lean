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

/-- Prime counts and logarithm checkpoints from `886145042` through `886564237`. -/
def gs2537 : List (ℕ × ℕ × ℕ) := [(18667, 20602412262, 20602412267), (18419, 0, 0), (18501, 0, 0),
  (18749, 0, 0), (18729, 0, 0), (19099, 0, 0), (19222, 0, 0), (18955, 0, 0), (18708, 0, 0), (18996,
  0, 0), (18584, 0, 0), (18276, 0, 0), (18275, 0, 0), (18275, 0, 0), (18852, 0, 0), (19759, 0, 0),
  (20397, 0, 0), (19738, 0, 0), (19615, 0, 0), (19985, 0, 0), (19800, 0, 0), (19594, 0, 0)]

theorem chunk2537 : resEqT (outerT3 2 1 1 10 886145042 886104172815670092 886106721911996212
  20602391179 20602391217 gs2537)
    886564237 886523745104259822 886526294639146749 20602864125 20602864159 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
