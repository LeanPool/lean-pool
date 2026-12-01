/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface
public import LeanPool.BurnsideX.ART.Semicanonical.WinnerBounds

/-! # Forced comparisons outside the winner's ambiguous central band -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n N : ℕ} {lengths : Fin N → ℕ}
  {signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {cost : Fin N → Bool → Bool → Bool → ℚ}
  (h : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)

include h

/-- A side of measure at most n/2−77 is shorter than every configuration of
its opposite side, after arbitrary independent neighbouring choices. -/
theorem rank_certification_side_lt_of_small_measure
    (j : Fin N) (l own q : Bool)
    (hsmall : cost j l own q ≤ (n : ℚ) / 2 - 77) (l' q' l'' q'' : Bool) :
    cost j l' own q' < cost j l'' (!own) q'' := by
  have hbudget : (n : ℚ) - 30 < cost j l own q + cost j l (!own) q := by
    cases own <;> simpa only [Bool.not_false, Bool.not_true, add_comm] using
      (h.complement_budget j l q).1
  exact winner_side_lt_of_small_measure (n : ℚ)
    (cost j l own q) (cost j l (!own) q) (cost j l' own q') (cost j l'' (!own) q'')
    hsmall hbudget (h.diameter j own l' q' l q).1
    (h.diameter j (!own) l q l'' q'').1

/-- A side of measure at least n/2+77 is longer than every configuration
of its opposite side, uniformly in the neighbouring choices. -/
theorem rank_certification_side_gt_of_large_measure
    (j : Fin N) (l own q : Bool)
    (hlarge : (n : ℚ) / 2 + 77 ≤ cost j l own q) (l' q' l'' q'' : Bool) :
    cost j l'' (!own) q'' < cost j l' own q' := by
  have hbudget : cost j l own q + cost j l (!own) q < (n : ℚ) + 30 := by
    cases own <;> simpa only [Bool.not_false, Bool.not_true, add_comm] using
      (h.complement_budget j l q).2
  exact winner_side_gt_of_large_measure (n : ℚ)
    (cost j l own q) (cost j l (!own) q) (cost j l' own q') (cost j l'' (!own) q'')
    hlarge hbudget (h.diameter j own l q l' q').1
    (h.diameter j (!own) l'' q'' l q).1

end

end BurnsideX.Proof
