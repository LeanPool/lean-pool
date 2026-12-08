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

/-- Prime counts and logarithm checkpoints from `695556136` through `695963398`. -/
def gs2074 : List (ℕ × ℕ × ℕ) := [(20610, 20360251907, 20360251912), (20846, 0, 0), (21328, 0, 0),
  (21302, 0, 0), (21396, 0, 0), (20908, 0, 0), (20834, 0, 0), (20592, 0, 0), (20268, 0, 0), (20122,
  0, 0), (20700, 0, 0), (20138, 0, 0), (20142, 0, 0), (19630, 0, 0), (19746, 0, 0), (19284, 0, 0),
  (19440, 0, 0), (19716, 0, 0), (19974, 0, 0), (20286, 0, 0)]

theorem chunk2074 : resEqT (outerT3 2 1 1 10 695556136 695535839388262865 695538112824423363
  20360222259 20360222301 gs2074)
    695963398 695943456602408681 695945730625429410 20360807607 20360807648 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
