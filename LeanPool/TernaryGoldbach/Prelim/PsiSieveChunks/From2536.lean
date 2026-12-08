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

/-- Prime counts and logarithm checkpoints from `885735829` through `886145042`. -/
def gs2536 : List (ℕ × ℕ × ℕ) := [(18048, 20601949676, 20601949681), (18378, 0, 0), (18109, 0, 0),
  (18419, 0, 0), (18233, 0, 0), (18872, 0, 0), (18502, 0, 0), (18583, 0, 0), (18028, 0, 0), (18007,
  0, 0), (17883, 0, 0), (18687, 0, 0), (18439, 0, 0), (18399, 0, 0), (18542, 0, 0), (19223, 0, 0),
  (19366, 0, 0), (19264, 0, 0), (19326, 0, 0), (19161, 0, 0), (18996, 0, 0), (18748, 0, 0)]

theorem chunk2536 : resEqT (outerT3 2 1 1 10 885735829 885694354858735594 885696903536820953
  20601929287 20601929319 gs2536)
    886145042 886104172815670092 886106721911996212 20602391179 20602391217 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
