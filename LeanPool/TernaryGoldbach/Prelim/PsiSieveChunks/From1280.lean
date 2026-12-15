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

/-- Prime counts and logarithm checkpoints from `371727506` through `372116743`. -/
def gs1280 : List (ℕ × ℕ × ℕ) := [(7756, 19733692495, 19733692500), (7736, 0, 0), (7953, 0, 0),
  (8288, 0, 0), (8861, 0, 0), (9019, 0, 0), (9137, 0, 0), (9414, 0, 0), (9630, 0, 0), (9828, 0, 0),
  (9986, 0, 0), (9966, 0, 0), (9789, 0, 0), (9650, 0, 0), (9848, 0, 0), (10144, 0, 0), (10025, 0,
  0), (10420, 0, 0), (9848, 0, 0), (9730, 0, 0), (10301, 0, 0), (9986, 0, 0), (10539, 0, 0), (10716,
  0, 0), (10697, 0, 0), (10696, 0, 0), (10776, 0, 0), (10144, 0, 0), (10223, 0, 0), (10400, 0, 0),
  (10026, 0, 0), (9868, 0, 0), (9650, 0, 0), (9927, 0, 0), (10125, 0, 0), (9611, 0, 0), (9690, 0,
  0), (9335, 0, 0), (9453, 0, 0), (10046, 0, 0)]

theorem chunk1280 : resEqT (outerT3 2 1 1 10 371727506 371696701685263392 371698388566000311
  19733671604 19733671663 gs1280)
    372116743 372087892315238204 372089579717897513 19734718151 19734718225 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
