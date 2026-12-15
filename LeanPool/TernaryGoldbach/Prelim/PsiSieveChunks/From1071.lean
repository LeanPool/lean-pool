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

/-- Prime counts and logarithm checkpoints from `286608726` through `287009179`. -/
def gs1071 : List (ℕ × ℕ × ℕ) := [(12561, 19473672342, 19473672347), (12542, 0, 0), (12347, 0, 0),
  (12405, 0, 0), (12562, 0, 0), (12405, 0, 0), (12386, 0, 0), (11958, 0, 0), (12211, 0, 0), (11529,
  0, 0), (11763, 0, 0), (11315, 0, 0), (11432, 0, 0), (11237, 0, 0), (11121, 0, 0), (11432, 0, 0),
  (11471, 0, 0), (11705, 0, 0), (11549, 0, 0), (11782, 0, 0), (11725, 0, 0), (11665, 0, 0), (11491,
  0, 0), (11666, 0, 0), (12036, 0, 0), (12172, 0, 0), (12056, 0, 0), (11646, 0, 0), (11939, 0, 0),
  (11374, 0, 0), (11101, 0, 0), (11452, 0, 0), (11258, 0, 0), (11159, 0, 0)]

theorem chunk1071 : resEqT (outerT3 2 1 1 10 286608726 286587428411385183 286588919329443125
  19473628472 19473628568 gs1071)
    287009179 286987002251537311 286988494014115548 19475024709 19475024802 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
