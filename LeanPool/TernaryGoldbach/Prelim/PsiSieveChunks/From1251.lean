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

/-- Prime counts and logarithm checkpoints from `360118890` through `360520368`. -/
def gs1251 : List (ℕ × ℕ × ℕ) := [(12097, 19701978374, 19701978379), (11467, 0, 0), (11310, 0, 0),
  (11625, 0, 0), (11171, 0, 0), (10798, 0, 0), (10561, 0, 0), (11171, 0, 0), (11074, 0, 0), (11388,
  0, 0), (11684, 0, 0), (11034, 0, 0), (10738, 0, 0), (10463, 0, 0), (10502, 0, 0), (10029, 0, 0),
  (9832, 0, 0), (10206, 0, 0), (9793, 0, 0), (10049, 0, 0), (9950, 0, 0), (9615, 0, 0), (9497, 0,
  0), (9399, 0, 0), (9340, 0, 0), (8965, 0, 0), (8945, 0, 0), (9084, 0, 0), (9004, 0, 0), (9103, 0,
  0), (8887, 0, 0), (8650, 0, 0), (8808, 0, 0), (8965, 0, 0), (9182, 0, 0), (9162, 0, 0), (9359, 0,
  0), (9695, 0, 0), (9517, 0, 0), (9359, 0, 0)]

theorem chunk1251 : resEqT (outerT3 2 1 1 10 360118890 360093034214477055 360094701253546746
  19701944749 19701944824 gs1251)
    360520368 360491162407910161 360492830015391832 19703058974 19703059048 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
