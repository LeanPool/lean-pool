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

/-- Prime counts and logarithm checkpoints from `882041130` through `882447253`. -/
def gs2527 : List (ℕ × ℕ × ℕ) := [(21958, 20597774137, 20597774142), (22102, 0, 0), (22741, 0, 0),
  (23111, 0, 0), (23503, 0, 0), (22515, 0, 0), (22802, 0, 0), (22432, 0, 0), (22288, 0, 0), (22267,
  0, 0), (22391, 0, 0), (22061, 0, 0), (22144, 0, 0), (22617, 0, 0), (22823, 0, 0), (23092, 0, 0),
  (22473, 0, 0), (22803, 0, 0)]

theorem chunk2527 : resEqT (outerT3 2 1 1 10 882041130 882003690285770290 882006234337599136
  20597749229 20597749261 gs2527)
    882447253 882410582513200853 882413127070651159 20598209559 20598209591 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
