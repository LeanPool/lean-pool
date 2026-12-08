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

/-- Prime counts and logarithm checkpoints from `885332929` through `885735829`. -/
def gs2535 : List (ℕ × ℕ × ℕ) := [(20994, 20601498034, 20601498039), (20643, 0, 0), (19923, 0, 0),
  (19675, 0, 0), (20004, 0, 0), (20294, 0, 0), (19428, 0, 0), (18851, 0, 0), (18439, 0, 0), (18151,
  0, 0), (18315, 0, 0), (18048, 0, 0), (18501, 0, 0), (19263, 0, 0), (19140, 0, 0), (18789, 0, 0),
  (18996, 0, 0), (19283, 0, 0), (18790, 0, 0), (18378, 0, 0), (18995, 0, 0)]

theorem chunk2535 : resEqT (outerT3 2 1 1 10 885332929 885294414223549003 885296962480127895
  20601474307 20601474340 gs2535)
    885735829 885694354858735594 885696903536820953 20601929287 20601929319 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
