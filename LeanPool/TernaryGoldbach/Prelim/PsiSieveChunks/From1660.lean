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

/-- Prime counts and logarithm checkpoints from `525892653` through `526283084`. -/
def gs1660 : List (ℕ × ℕ × ℕ) := [(9739, 20080626184, 20080626189), (9800, 0, 0), (9860, 0, 0),
  (9418, 0, 0), (9439, 0, 0), (9759, 0, 0), (9620, 0, 0), (10000, 0, 0), (10322, 0, 0), (9860, 0,
  0), (9800, 0, 0), (9639, 0, 0), (9760, 0, 0), (10462, 0, 0), (10162, 0, 0), (9499, 0, 0), (9538,
  0, 0), (9499, 0, 0), (10262, 0, 0), (9619, 0, 0), (9378, 0, 0), (9539, 0, 0), (9117, 0, 0), (8957,
  0, 0), (8776, 0, 0), (9277, 0, 0), (9319, 0, 0), (9619, 0, 0), (9940, 0, 0), (9961, 0, 0), (10101,
  0, 0), (10001, 0, 0), (10121, 0, 0), (10102, 0, 0), (10201, 0, 0), (10343, 0, 0), (9699, 0, 0),
  (10001, 0, 0), (9780, 0, 0), (10142, 0, 0)]

theorem chunk1660 : resEqT (outerT3 2 1 1 10 525892653 525856528270437149 525858521529020448
  20080607639 20080607696 gs1660)
    526283084 526246922396544627 526248916016723570 20081349779 20081349835 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
