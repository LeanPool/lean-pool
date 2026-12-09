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

/-- Prime counts and logarithm checkpoints from `992883301` through `993294159`. -/
def gs2796 : List (ℕ × ℕ × ℕ) := [(28216, 20716152109, 20716152114), (29045, 0, 0), (29293, 0, 0),
  (29356, 0, 0), (29024, 0, 0), (29087, 0, 0), (28403, 0, 0), (29687, 0, 0), (29087, 0, 0), (29687,
  0, 0), (29377, 0, 0), (30185, 0, 0), (30164, 0, 0), (30247, 0, 0)]

theorem chunk2796 : resEqT (outerT3 2 1 1 10 992883301 992848497245090291 992851174957822090
  20716123679 20716123711 gs2796)
    993294159 993261870610779097 993264548913663839 20716537396 20716537425 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
