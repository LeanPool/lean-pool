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

/-- Prime counts and logarithm checkpoints from `768599784` through `769006673`. -/
def gs2252 : List (ℕ × ℕ × ℕ) := [(12440, 20460097138, 20460097143), (12747, 0, 0), (12195, 0, 0),
  (11601, 0, 0), (11704, 0, 0), (11765, 0, 0), (11274, 0, 0), (11274, 0, 0), (11294, 0, 0), (11499,
  0, 0), (11315, 0, 0), (11377, 0, 0), (11601, 0, 0), (12420, 0, 0), (12420, 0, 0), (12910, 0, 0),
  (12645, 0, 0), (12727, 0, 0), (12686, 0, 0), (12829, 0, 0), (12645, 0, 0), (12706, 0, 0), (12523,
  0, 0), (12706, 0, 0), (13382, 0, 0), (13074, 0, 0), (13136, 0, 0), (12748, 0, 0), (12399, 0, 0),
  (12605, 0, 0), (13258, 0, 0), (12482, 0, 0), (12502, 0, 0)]

theorem chunk2252 : resEqT (outerT3 2 1 1 10 768599784 768556777451080597 768559157551253857
  20460080933 20460080980 gs2252)
    769006673 768963651725779749 768966032146006058 20460610183 20460610223 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
