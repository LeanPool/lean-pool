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

/-- Prime counts and logarithm checkpoints from `870464556` through `870884242`. -/
def gs2499 : List (ℕ × ℕ × ℕ) := [(28146, 20584569931, 20584569936), (27820, 0, 0), (27944, 0, 0),
  (27864, 0, 0), (27888, 0, 0), (27612, 0, 0), (28192, 0, 0), (28440, 0, 0), (28316, 0, 0), (28354,
  0, 0), (27950, 0, 0), (28074, 0, 0), (27754, 0, 0), (27576, 0, 0), (27756, 0, 0)]

theorem chunk2499 : resEqT (outerT3 2 1 1 10 870464556 870436925250601113 870439452343128233
  20584537583 20584537617 gs2499)
    870884242 870856895578259892 870859423326816367 20585019606 20585019639 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
