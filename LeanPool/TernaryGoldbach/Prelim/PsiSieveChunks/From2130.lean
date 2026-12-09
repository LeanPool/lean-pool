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

/-- Prime counts and logarithm checkpoints from `718624284` through `719034670`. -/
def gs2130 : List (ℕ × ℕ × ℕ) := [(25819, 20392885151, 20392885156), (26389, 0, 0), (26553, 0, 0),
  (26328, 0, 0), (26491, 0, 0), (26961, 0, 0), (26818, 0, 0), (26104, 0, 0), (24982, 0, 0), (24453,
  0, 0), (25105, 0, 0), (25064, 0, 0), (24656, 0, 0), (24881, 0, 0), (24656, 0, 0), (25126, 0, 0)]

theorem chunk2130 : resEqT (outerT3 2 1 1 10 718624284 718596488890817535 718598799854534800
  20392849205 20392849244 gs2130)
    719034670 719006512897449385 719008824579698866 20393420114 20393420155 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
