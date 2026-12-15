/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 9 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `7229484` to `7293721`. -/
def windows9Part4 : List (ℕ × ℕ) :=
  [(3184, 65), (3168, 65), (3176, 65), (3245, 65), (3203, 65), (3073, 65), (3105, 65), (3308,
  65), (3430, 65), (3401, 65), (3232, 65), (3203, 65), (3198, 65), (3187, 65), (3161, 65),
  (3182, 65), (3277, 65), (3337, 65), (3176, 65), (2991, 65)]

theorem witness9Part4 : walkM windows9Part4 7229484 (-578) = some (7293721, -636) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `7293721` to `7350701`. -/
def windows9Part5 : List (ℕ × ℕ) :=
  [(2975, 65), (2910, 65), (2859, 65), (2756, 65), (2619, 65), (2646, 65), (2799, 65), (2907,
  65), (2773, 65), (2616, 65), (2676, 65), (2724, 65), (2731, 65), (2788, 65), (2893, 65),
  (2988, 65), (2991, 65), (2981, 65), (3157, 65), (3191, 65)]

theorem witness9Part5 : walkM windows9Part5 7293721 (-636) = some (7350701, -606) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
