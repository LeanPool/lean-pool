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

/-- Prime counts and logarithm checkpoints from `936678582` through `937101962`. -/
def gs2660 : List (ℕ × ℕ × ℕ) := [(25679, 20657878165, 20657878170), (25947, 0, 0), (25327, 0, 0),
  (25865, 0, 0), (26319, 0, 0), (25596, 0, 0), (25864, 0, 0), (25328, 0, 0), (25018, 0, 0), (24501,
  0, 0), (24212, 0, 0), (24068, 0, 0), (23819, 0, 0), (23902, 0, 0), (24275, 0, 0), (23778, 0, 0),
  (23882, 0, 0)]

theorem chunk2660 : resEqT (outerT3 2 1 1 10 936678582 936643050653452880 936645658107094899
  20657850736 20657850767 gs2660)
    937101962 937065177524622530 937067785522396097 20658302636 20658302668 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
