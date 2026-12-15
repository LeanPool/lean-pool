/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 12 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `9885796` to `9952450`. -/
def windows12Part8 : List (ℕ × ℕ) :=
  [(3438, 66), (3230, 66), (3256, 66), (3420, 66), (3560, 66), (3704, 66), (3673, 66), (3523,
  66), (3469, 66), (3533, 66), (3462, 66), (3184, 66), (3010, 66), (3038, 66), (3097, 66),
  (3100, 66), (3196, 66), (3184, 66), (3253, 66), (3324, 66)]

theorem witness12Part8 : walkM windows12Part8 9885796 711 = some (9952450, 807) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `9952450` to `10007948`. -/
def windows12Part9 : List (ℕ × ℕ) :=
  [(3270, 66), (3236, 66), (3240, 66), (3270, 66), (3186, 66), (3244, 66), (3218, 66), (3079,
  66), (2993, 67), (2748, 67), (2518, 67), (2448, 67), (2408, 67), (2334, 67), (2256, 67),
  (2358, 67), (2422, 67), (2372, 67), (2404, 67), (2494, 67)]

theorem witness12Part9 : walkM windows12Part9 9952450 807 = some (10007948, 1043) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
