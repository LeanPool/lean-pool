/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMarginalSides

/-! # A marginal original side wins every actual minimum comparison -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An actual sub-78 original configuration is shorter than every opposite
configuration. Hence any winner comparison selects its original orientation,
regardless of the minimizing neighbour witnesses. -/
theorem winner_choice_false_of_marginal_profile {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (h : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 491 ≤ n) (minimum : Bool → Bool × Bool) (bit : Bool)
    (j : Fin N) (l q : Bool) (hsmall : cost j l false q < 78)
    (hwinner : cost j (minimum bit).1 bit (minimum bit).2 ≤
      cost j (minimum (!bit)).1 (!bit) (minimum (!bit)).2) : bit = false := by
  have hnQ : (491 : ℚ) ≤ n := by exact_mod_cast hn
  obtain ⟨hshort, hlong⟩ := rank_certification_marginal_side_bounds h j l false q hsmall
  cases bit with
  | false => rfl
  | true =>
    simp only [Bool.not_true] at hwinner
    simp only [Bool.not_false] at hlong
    have hs := hshort (minimum false).1 (minimum false).2
    have hl := hlong (minimum true).1 (minimum true).2
    exfalso
    linarith only [hnQ, hs, hl, hwinner]

end BurnsideX.Proof
