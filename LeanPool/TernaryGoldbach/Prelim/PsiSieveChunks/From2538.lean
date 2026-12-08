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

/-- Prime counts and logarithm checkpoints from `886564237` through `886968688`. -/
def gs2538 : List (ℕ × ℕ × ℕ) := [(19058, 20602885636, 20602885641), (20192, 0, 0), (21159, 0, 0),
  (21201, 0, 0), (20604, 0, 0), (21181, 0, 0), (20521, 0, 0), (19882, 0, 0), (20151, 0, 0), (20768,
  0, 0), (20357, 0, 0), (20006, 0, 0), (20151, 0, 0), (19347, 0, 0), (19738, 0, 0), (19718, 0, 0),
  (20254, 0, 0), (19924, 0, 0), (20357, 0, 0), (19882, 0, 0)]

theorem chunk2538 : resEqT (outerT3 2 1 1 10 886564237 886523745104259822 886526294639146749
  20602864125 20602864159 gs2538)
    886968688 886928904669556150 886931454653502810 20603320219 20603320260 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
