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

/-- Prime counts and logarithm checkpoints from `371368660` through `371727506`. -/
def gs1279 : List (ℕ × ℕ × ℕ) := [(9570, 19732731587, 19732731592), (9532, 0, 0), (8998, 0, 0),
  (8821, 0, 0), (8506, 0, 0), (8821, 0, 0), (9275, 0, 0), (9571, 0, 0), (9452, 0, 0), (9433, 0, 0),
  (9393, 0, 0), (9256, 0, 0), (9492, 0, 0), (9610, 0, 0), (9630, 0, 0), (9729, 0, 0), (9847, 0, 0),
  (9532, 0, 0), (8999, 0, 0), (9176, 0, 0), (9315, 0, 0), (9314, 0, 0), (9058, 0, 0), (9078, 0, 0),
  (8802, 0, 0), (8742, 0, 0), (8624, 0, 0), (8426, 0, 0), (8545, 0, 0), (8565, 0, 0), (8900, 0, 0),
  (8901, 0, 0), (8841, 0, 0), (8663, 0, 0), (8190, 0, 0), (7973, 0, 0), (7992, 0, 0), (8309, 0, 0),
  (8091, 0, 0), (7874, 0, 0)]

theorem chunk1279 : resEqT (outerT3 2 1 1 10 371368660 371339689068364041 371341375510234580
  19732705787 19732705854 gs1279)
    371727506 371696701685263392 371698388566000311 19733671604 19733671663 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
