/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface

/-! # At least one oriented side is uniformly short for certification -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Of the two original orientations, one remains strictly below n/2+77
for every choice of its neighbours. Start with a side no longer than its
complement; the n+30 budget puts it below n/2+15, and the strict 62-period
diameter controls every other configuration. -/
theorem exists_uniformly_short_rank_certification_side
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (h : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (j : Fin N) :
    ∃ own : Bool, ∀ l q, cost j l own q < (n : ℚ) / 2 + 77 := by
  have hbudget := (h.complement_budget j false false).2
  by_cases hmin : cost j false false false ≤ cost j false true false
  · refine ⟨false, ?_⟩
    intro l q
    have hchange := (h.diameter j false l q false false).1
    linarith only [hbudget, hmin, hchange]
  · refine ⟨true, ?_⟩
    intro l q
    have hmin' : cost j false true false < cost j false false false := lt_of_not_ge hmin
    have hchange := (h.diameter j true l q false false).1
    linarith only [hbudget, hmin', hchange]

/-- In particular at least one side lies below either allowed certification
threshold, simultaneously before and after toggling the next neighbour. -/
theorem exists_rank_certification_side_below_threshold
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (h : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (j : Fin N) (threshold : ℚ) (hthreshold : (n : ℚ) / 2 + 77 ≤ threshold) :
    ∃ own : Bool, ∀ l q, cost j l own q < threshold := by
  obtain ⟨own, hshort⟩ := exists_uniformly_short_rank_certification_side h j
  exact ⟨own, fun l q => (hshort l q).trans_le hthreshold⟩

end BurnsideX.Proof
