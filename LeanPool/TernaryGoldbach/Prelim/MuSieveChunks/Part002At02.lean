/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 2 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `3196714` to `3228240`. -/
def windows2Part2 : List (ℕ × ℕ) :=
  [(1999, 60), (1797, 60), (1696, 60), (1727, 60), (1739, 60), (1788, 60), (1824, 60), (1741,
  60), (1667, 60), (1618, 60), (1592, 60), (1518, 60), (1398, 60), (1332, 60), (1351, 60),
  (1331, 60), (1277, 60), (1312, 60), (1399, 60), (1420, 60)]

theorem witness2Part2 : walkM windows2Part2 3196714 (-391) = some (3228240, -593) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `3228240` to `3253865`. -/
def windows2Part3 : List (ℕ × ℕ) :=
  [(1402, 60), (1360, 60), (1323, 60), (1264, 60), (1247, 60), (1264, 60), (1286, 60), (1280,
  60), (1230, 60), (1217, 60), (1241, 60), (1258, 60), (1309, 60), (1285, 60), (1260, 60),
  (1327, 60), (1329, 60), (1279, 60), (1237, 60), (1227, 60)]

theorem witness2Part3 : walkM windows2Part3 3228240 (-593) = some (3253865, -654) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
