/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface

/-! # Marginal certification bounds from the coupled reserve -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem rat_add_nat_eq {a b c : ℕ} (h : a + b = c) :
    (a : ℚ) + (b : ℚ) = (c : ℚ) :=
  (Nat.cast_add a b).symm.trans (congrArg (fun k : ℕ => (k : ℚ)) h)

section

variable {m n N : ℕ} {lengths : Fin N → ℕ}
  {signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {cost : Fin N → Bool → Bool → Bool → ℚ}
  (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
  (hReserve : RankCertificationCoupledReserve cost)

include hTables hReserve in
/-- A genuinely short row bounds every row in its own orientation by 139.
Use the complement budget at the queried corner to gain a full period on
the opposite side. -/
theorem rank_certification_marginal_side_bounds_of_coupled_reserve
    (j : Fin N) (l own q : Bool) (hSmall : cost j l own q < 78) :
    (∀ l' q', cost j l' own q' < 139) ∧
      ∀ l' q', (n : ℚ) - 169 < cost j l' (!own) q' := by
  have hLow (l' q' : Bool) : cost j l' own q' < 139 := by
    apply lt_of_not_ge
    intro hHigh
    have hInitial : ((78 : ℕ) : ℚ) + 61 ≤ cost j l' own q' := by
      rw [Nat.cast_ofNat, (show (78 : ℚ) + 61 = 139 from by
        simpa only [Nat.cast_ofNat] using rat_add_nat_eq (show (78 : ℕ) + 61 = 139 from rfl))]
      exact hHigh
    exact hSmall.not_gt (by
      simpa only [Nat.cast_ofNat] using hReserve j own l' q' l q 78 hInitial)
  refine ⟨hLow, ?_⟩
  intro l' q'
  have hPair : (n : ℚ) - 30 < cost j l' own q' + cost j l' (!own) q' := by
    cases own
    · exact (hTables.complement_budget j l' q').1
    · simpa only [Bool.not_true, add_comm] using (hTables.complement_budget j l' q').1
  calc
    (n : ℚ) - 169 = ((n : ℚ) - 30) - 139 := by
      rw [sub_sub, (show (30 : ℚ) + 139 = 169 from by
        simpa only [Nat.cast_ofNat] using rat_add_nat_eq (show (30 : ℕ) + 139 = 169 from rfl))]
    _ < (cost j l' own q' + cost j l' (!own) q') - cost j l' own q' :=
      sub_lt_sub hPair (hLow l' q')
    _ = _ := add_sub_cancel_left _ _

include hTables hReserve in
theorem rank_certification_marginal_side_threshold_bounds_of_coupled_reserve
    (j : Fin N) (l own q : Bool) (hSmall : cost j l own q < 78)
    (threshold : ℚ) (hLow : 139 ≤ threshold) (hHigh : threshold ≤ (n : ℚ) - 169) :
    (∀ l' q', cost j l' own q' < threshold) ∧
      ∀ l' q', threshold < cost j l' (!own) q' := by
  obtain ⟨hShort, hLong⟩ := rank_certification_marginal_side_bounds_of_coupled_reserve
    hTables hReserve j l own q hSmall
  exact ⟨fun l' q' => (hShort l' q').trans_le hLow, fun l' q' => hHigh.trans_lt (hLong l' q')⟩

end

/-- The ordinary scan thresholds lie in the improved marginal band. -/
theorem rank_certification_marginal_threshold_band {n : ℕ} (hn : 491 ≤ n) (bit : Bool) :
    140 ≤ ((n / 2 : ℕ) : ℚ) + 46 + (if bit then 31 else 0) ∧
      ((n / 2 : ℕ) : ℚ) + 46 + (if bit then 31 else 0) ≤ (n : ℚ) - 169 :=
  (integral_scan_band ((Nat.le_add_right 491 0).trans hn) (fun _ => bit) 0).2

end BurnsideX.Proof
