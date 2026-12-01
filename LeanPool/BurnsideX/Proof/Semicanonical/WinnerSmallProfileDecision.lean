/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSideComparison

/-! # A uniformly small original side wins any actual minimum comparison -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- One original configuration below the small-side cutoff forces the
original decision, even when the two selected minima use different neighbour
witnesses. This uses the proved table diameter and complement budget. -/
theorem winner_choice_false_of_small_profile {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (h : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (minimum : Bool → Bool × Bool) (bit : Bool) (j : Fin N) (l q : Bool)
    (hsmall : cost j l false q ≤ (n : ℚ) / 2 - 77)
    (hwinner : cost j (minimum bit).1 bit (minimum bit).2 ≤
      cost j (minimum (!bit)).1 (!bit) (minimum (!bit)).2) : bit = false := by
  have hstrict := rank_certification_side_lt_of_small_measure h j l false q hsmall
    (minimum false).1 (minimum false).2 (minimum true).1 (minimum true).2
  simp only [Bool.not_false] at hstrict
  cases bit with
  | false => rfl
  | true =>
    simp only [Bool.not_true] at hwinner
    exact False.elim ((not_lt_of_ge hwinner) hstrict)

end BurnsideX.Proof
