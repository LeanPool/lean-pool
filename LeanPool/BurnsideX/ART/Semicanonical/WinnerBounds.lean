/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith

/-! # Quantitative comparisons in the winner-side argument -/

@[expose] public section

namespace ART

/-- A sufficiently small side stays shorter than its complement after
independently changing each side by fewer than 62 periods. -/
theorem winner_side_lt_of_small_measure (n u v u' v' : ℚ)
    (hu : u ≤ n / 2 - 77) (hbudget : n - 30 < u + v)
    (hgrowth : u' < u + 62) (hshrink : v < v' + 62) : u' < v' := by
  linarith only [hu, hbudget, hgrowth, hshrink]

/-- The opposite comparison for a sufficiently large side, using the
actual upper complement budget and the same two-neighbour allowance. -/
theorem winner_side_gt_of_large_measure (n u v u' v' : ℚ)
    (hu : n / 2 + 77 ≤ u) (hbudget : u + v < n + 30)
    (hshrink : u < u' + 62) (hgrowth : v' < v + 62) : v' < u' := by
  linarith only [hu, hbudget, hshrink, hgrowth]

/-- The repaired numerical conclusion in `can subset scan`. The candidate
inequality must come from a proof of admissibility of the final complementary
configuration. It is an explicit premise here, not a deferred Basic law. -/
theorem winner_measure_le_of_complement_comparison (n f fmin g gmin : ℚ)
    (hbudget : f + g < n + 30) (htransport : f < fmin + 62)
    (hcandidate : gmin ≤ g) (hwinner : fmin ≤ gmin) : f ≤ n / 2 + 46 := by
  linarith only [hbudget, htransport, hcandidate, hwinner]

end ART
