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

/-- Prime counts and logarithm checkpoints from `993294159` through `993705150`. -/
def gs2797 : List (ℕ × ℕ × ℕ) := [(30744, 20716568359, 20716568364), (30019, 0, 0), (29833, 0, 0),
  (29792, 0, 0), (29770, 0, 0), (29751, 0, 0), (29377, 0, 0), (28983, 0, 0), (28984, 0, 0), (28549,
  0, 0), (28735, 0, 0), (29274, 0, 0), (28818, 0, 0), (28362, 0, 0)]

theorem chunk2797 : resEqT (outerT3 2 1 1 10 993294159 993261870610779097 993264548913663839
  20716537396 20716537425 gs2797)
    993705150 993671005311596592 993673684198564799 20716951076 20716951106 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
