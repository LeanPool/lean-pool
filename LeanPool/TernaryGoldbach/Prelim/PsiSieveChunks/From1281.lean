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

/-- Prime counts and logarithm checkpoints from `372116743` through `372516934`. -/
def gs1281 : List (ℕ × ℕ × ℕ) := [(9729, 19734744330, 19734744335), (10085, 0, 0), (9849, 0, 0),
  (10006, 0, 0), (10025, 0, 0), (10362, 0, 0), (10006, 0, 0), (10440, 0, 0), (10223, 0, 0), (10204,
  0, 0), (10322, 0, 0), (10460, 0, 0), (10341, 0, 0), (9888, 0, 0), (9888, 0, 0), (10204, 0, 0),
  (10243, 0, 0), (10776, 0, 0), (10756, 0, 0), (10638, 0, 0), (10736, 0, 0), (10480, 0, 0), (11191,
  0, 0), (10835, 0, 0), (10914, 0, 0), (10816, 0, 0), (10657, 0, 0), (10717, 0, 0), (10165, 0, 0),
  (9947, 0, 0), (10085, 0, 0), (10184, 0, 0), (10303, 0, 0), (10302, 0, 0), (9790, 0, 0), (10006, 0,
  0), (9632, 0, 0), (9908, 0, 0), (9078, 0, 0)]

theorem chunk1281 : resEqT (outerT3 2 1 1 10 372116743 372087892315238204 372089579717897513
  19734718151 19734718225 gs1281)
    372516934 372487373033610128 372489060995684843 19735793020 19735793092 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
