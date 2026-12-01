/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.MeasureTableData
public import LeanPool.BurnsideX.Proof.Semicanonical.IntegralMeasureBounds

/-! # Integral short-side bounds for the actual certification tables -/

@[expose] public section

namespace BurnsideX.Proof

/-- The integral reserve gives a uniformly short orientation at the natural
half. The table remains the realized table used by the geometric scan. -/
theorem exists_short_side_natural_half
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 30 ≤ n) (j : Fin N) :
    ∃ own : Bool, ∀ l q, cost j l own q < ((n / 2 : ℕ) : ℚ) + 46 := by
  obtain ⟨k, hsum, hcap⟩ := exists_natural_half_comparison_offset hn
  obtain ⟨own, hshort⟩ := exists_uniformly_short_side_of_integral_reserve
    (fun own (p : Bool × Bool) => cost j p.1 own p.2) (n : ℚ) k
    (fun p => (hTables.complement_budget j p.1 p.2).2)
    (fun own p q => hTables.coupled_reserve j own p.1 p.2 q.1 q.2 k) hsum
  exact ⟨own, fun l q => (hshort (l, q)).trans_eq hcap⟩

/-- Matching complete cost tables have a unique possible high orientation
above the natural-half floor. -/
theorem high_integral_rows_own_eq_of_matching_tables
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 30 ≤ n) (i j : Fin N) (l o z l' o' z' : Bool)
    (hMatch : ∀ x b y, cost i x b y = cost j x b y)
    (hi : ((n / 2 : ℕ) : ℚ) + 46 < cost i l o z)
    (hj : ((n / 2 : ℕ) : ℚ) + 46 < cost j l' o' z') : o = o' := by
  obtain ⟨short, hshort⟩ := exists_short_side_natural_half hTables hn j
  rw [hMatch] at hi
  have hi' : o ≠ short := fun h => (not_lt_of_ge (hshort l z).le) (h ▸ hi)
  have hj' : o' ≠ short := fun h => (not_lt_of_ge (hshort l' z').le) (h ▸ hj)
  exact (Bool.eq_not_of_ne hi').trans (Bool.eq_not_of_ne hj').symm

end BurnsideX.Proof
