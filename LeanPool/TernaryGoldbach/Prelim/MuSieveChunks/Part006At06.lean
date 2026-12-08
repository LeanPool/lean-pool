/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 6 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `5519468` to `5589578`. -/
def windows6Part6 : List (ℕ × ℕ) :=
  [(3140, 63), (3210, 63), (3238, 63), (3246, 63), (3150, 63), (3034, 63), (2990, 63), (3125,
  63), (3312, 63), (3319, 63), (3254, 63), (3440, 63), (3706, 63), (3780, 63), (3846, 63),
  (3970, 63), (4096, 63), (4096, 63), (4066, 63), (4092, 63)]

theorem witness6Part6 : walkM windows6Part6 5519468 (-408) = some (5589578, -96) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `5589578` to `5668737`. -/
def windows6Part7 : List (ℕ × ℕ) :=
  [(4032, 63), (3862, 63), (3894, 63), (4096, 63), (4096, 63), (4096, 63), (4096, 63), (4096,
  63), (4096, 63), (4096, 63), (4096, 63), (4096, 63), (3958, 63), (3874, 63), (3803, 63),
  (3739, 63), (3873, 63), (3861, 63), (3752, 63), (3647, 63)]

theorem witness6Part7 : walkM windows6Part7 5589578 (-96) = some (5668737, 280) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
