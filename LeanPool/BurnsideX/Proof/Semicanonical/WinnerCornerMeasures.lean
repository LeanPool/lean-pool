/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface

/-! # Actual profile lengths at minimizing neighbour corners -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The prescribed neighbour masks realize their measure rows. Comparing
the positive minimum with the other corner gives the physical length
inequality, and a scalar tie gives equality of the two actual side lengths. -/
theorem winner_minimum_corner_profile_lengths {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (j : Fin N) (minimum : Bool → Bool × Bool) (corners : Bool → Finset (Fin N))
    (hcorners : ∀ own i, i ∈ corners own ↔
      (i ⋖ j ∧ (minimum own).1 = true) ∨ (j ⋖ i ∧ (minimum own).2 = true))
    (hminimum : cost j (minimum false).1 false (minimum false).2 ≤
      cost j (minimum true).1 false (minimum true).2) :
    j ∉ corners false ∧ j ∉ corners true ∧
      (signedOcc (corners false) j).2.1.length ≤ (signedOcc (corners true) j).2.1.length ∧
      (cost j (minimum false).1 false (minimum false).2 =
        cost j (minimum true).1 true (minimum true).2 →
        (signedOcc (corners false) j).2.1.length =
          (signedOcc (insert j (corners true)) j).2.1.length) := by
  classical
  have hsubset (own : Bool) : corners own ⊆ Finset.univ.erase j := by
    intro i hi
    have hne : i ≠ j := by
      rcases (hcorners own i).mp hi with ⟨hij, _⟩ | ⟨hji, _⟩
      · exact ne_of_lt hij.lt
      · exact ne_of_gt hji.lt
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
  have hnot (own : Bool) : j ∉ corners own := by
    intro hj
    exact (Finset.mem_erase.mp (hsubset own hj)).1 rfl
  have hleft (own : Bool) (i : Fin N) (hij : i ⋖ j) :
      i ∈ corners own ↔ (minimum own).1 = true := by
    rw [hcorners]
    constructor
    · rintro (⟨_, h⟩ | ⟨hji, _⟩)
      · exact h
      · exact False.elim (lt_asymm hij.lt hji.lt)
    · exact fun h => Or.inl ⟨hij, h⟩
  have hright (own : Bool) (i : Fin N) (hji : j ⋖ i) :
      i ∈ corners own ↔ (minimum own).2 = true := by
    rw [hcorners]
    constructor
    · rintro (⟨hij, _⟩ | ⟨_, h⟩)
      · exact False.elim (lt_asymm hij.lt hji.lt)
      · exact h
    · exact fun h => Or.inr ⟨hji, h⟩
  have hrow (own side : Bool) := hTables.represents j side (corners own)
    (minimum own).1 (minimum own).2 (hsubset own) (hleft own) (hright own)
  refine ⟨hnot false, hnot true, ?_, ?_⟩
  · rw [← hrow false false, ← hrow true false] at hminimum
    simp only [Bool.false_eq_true, ite_false] at hminimum
    have h := (div_le_div_iff_of_pos_right
      (Nat.cast_pos.mpr (hTables.period_pos j) : (0 : ℚ) < lengths j)).mp hminimum
    exact_mod_cast h
  · intro htie
    rw [← hrow false false, ← hrow true true] at htie
    simp only [Bool.false_eq_true, ite_false, ite_true] at htie
    have h := (div_left_inj₀
      (ne_of_gt (Nat.cast_pos.mpr (hTables.period_pos j) : (0 : ℚ) < lengths j))).mp htie
    exact_mod_cast h

end BurnsideX.Proof
