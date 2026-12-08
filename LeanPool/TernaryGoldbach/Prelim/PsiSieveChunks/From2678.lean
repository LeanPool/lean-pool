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

/-- Prime counts and logarithm checkpoints from `944090157` through `944498570`. -/
def gs2678 : List (ℕ × ℕ × ℕ) := [(21824, 20665755339, 20665755344), (21947, 0, 0), (21638, 0, 0),
  (22154, 0, 0), (22300, 0, 0), (22175, 0, 0), (21948, 0, 0), (21803, 0, 0), (21741, 0, 0), (22031,
  0, 0), (21534, 0, 0), (21204, 0, 0), (20481, 0, 0), (20171, 0, 0), (20708, 0, 0), (21183, 0, 0),
  (20956, 0, 0), (21576, 0, 0), (21039, 0, 0)]

theorem chunk2678 : resEqT (outerT3 2 1 1 10 944090157 944050528979728917 944053144454896519
  20665732206 20665732244 gs2678)
    944498570 944458267918595862 944460883843561476 20666164713 20666164746 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
