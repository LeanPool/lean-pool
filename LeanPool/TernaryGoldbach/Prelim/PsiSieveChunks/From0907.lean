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

/-- Prime counts and logarithm checkpoints from `221001042` through `221314833`. -/
def gs907 : List (ℕ × ℕ × ℕ) := [(6860, 19213709012, 19213709017), (7071, 0, 0), (7839, 0, 0),
  (7840, 0, 0), (7878, 0, 0), (8263, 0, 0), (8339, 0, 0), (8263, 0, 0), (8704, 0, 0), (8782, 0, 0),
  (8589, 0, 0), (7840, 0, 0), (7532, 0, 0), (7744, 0, 0), (7263, 0, 0), (7168, 0, 0), (7628, 0, 0),
  (7283, 0, 0), (7494, 0, 0), (7590, 0, 0), (7648, 0, 0), (7610, 0, 0), (7609, 0, 0), (7744, 0, 0),
  (7686, 0, 0), (7033, 0, 0), (6803, 0, 0), (7013, 0, 0), (7149, 0, 0), (7475, 0, 0), (7686, 0, 0),
  (8032, 0, 0), (8052, 0, 0), (8244, 0, 0), (8820, 0, 0), (8820, 0, 0), (8282, 0, 0), (8494, 0, 0),
  (9185, 0, 0), (8436, 0, 0)]

theorem chunk907 : resEqT (outerT3 2 1 1 10 221001042 220978170006618010 220979479731406813
  19213677934 19213678016 gs907)
    221314833 221293746804209428 221295057115074119 19215096781 19215096879 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
