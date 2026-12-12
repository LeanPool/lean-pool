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

/-- Prime counts and logarithm checkpoints from `755744522` through `756145555`. -/
def gs2220 : List (ℕ × ℕ × ℕ) := [(20097, 20443240533, 20443240538), (20546, 0, 0), (20362, 0, 0),
  (20546, 0, 0), (20506, 0, 0), (21159, 0, 0), (21773, 0, 0), (21405, 0, 0), (21691, 0, 0), (21160,
  0, 0), (21323, 0, 0), (21610, 0, 0), (21282, 0, 0), (21262, 0, 0), (21426, 0, 0), (20751, 0, 0),
  (21099, 0, 0), (21282, 0, 0), (21753, 0, 0)]

theorem chunk2220 : resEqT (outerT3 2 1 1 10 755744522 755709637484352031 755712004609797501
  20443213923 20443213963 gs2220)
    756145555 756112435075399751 756114802751602679 20443744428 20443744466 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
