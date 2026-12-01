/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.MeasureTableData
public import LeanPool.BurnsideX.Proof.Semicanonical.IntegralMeasureBounds
public import Mathlib.Data.Finset.Max

/-! # Actual finite profile minima and the sharp winning-side bound -/

@[expose] public section

namespace BurnsideX.Proof

/-- Choose an actual minimizing neighbour configuration for each orientation
from the same nonempty finite set of admissible configurations. -/
theorem exists_two_side_profile_minima (cost : Bool → Bool → Bool → ℚ)
    (admissible : Finset (Bool × Bool)) (hne : admissible.Nonempty) :
    ∃ minimum : Bool → Bool × Bool,
      (∀ own, minimum own ∈ admissible) ∧
      ∀ own, ∀ p ∈ admissible,
        cost (minimum own).1 own (minimum own).2 ≤ cost p.1 own p.2 := by
  have hchoose (own : Bool) :=
    admissible.exists_min_image (fun p => cost p.1 own p.2) hne
  let minimum := fun own => Classical.choose (hchoose own)
  have hspec (own : Bool) := Classical.choose_spec (hchoose own)
  exact ⟨minimum, fun own => (hspec own).1, fun own => (hspec own).2⟩

/-- A winning orientation lies strictly below the natural-half cap in
any admissible final configuration. The same final neighbouring choices
supply its opposite candidate in the actual compared set. -/
theorem rank_winner_profile_measure_lt_natural_half
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (h : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 30 ≤ n)
    (j : Fin N) (admissible : Finset (Bool × Bool))
    (minimum : Bool → Bool × Bool)
    (hmin : ∀ own, ∀ p ∈ admissible,
      cost j (minimum own).1 own (minimum own).2 ≤ cost j p.1 own p.2)
    (own : Bool)
    (hwinner : cost j (minimum own).1 own (minimum own).2 ≤
      cost j (minimum (!own)).1 (!own) (minimum (!own)).2)
    (actual : Bool × Bool) (hactual : actual ∈ admissible) :
    cost j actual.1 own actual.2 < ((n / 2 : ℕ) : ℚ) + 46 := by
  obtain ⟨k, hsum, hcap⟩ := exists_natural_half_comparison_offset hn
  have hbudget : cost j actual.1 own actual.2 +
      cost j actual.1 (!own) actual.2 < (n : ℚ) + 30 := by
    cases own with
    | false => exact (h.complement_budget j actual.1 actual.2).2
    | true =>
      exact (add_comm _ _).trans_lt (h.complement_budget j actual.1 actual.2).2
  have hbounded := winner_measure_lt_of_integral_reserve (n : ℚ)
    (cost j actual.1 own actual.2)
    (cost j (minimum own).1 own (minimum own).2)
    (cost j actual.1 (!own) actual.2)
    (cost j (minimum (!own)).1 (!own) (minimum (!own)).2)
    k hsum hbudget (h.coupled_reserve j own actual.1 actual.2 (minimum own).1 (minimum own).2 k)
    (hmin (!own) actual hactual) hwinner
  exact hbounded.trans_eq hcap

end BurnsideX.Proof
