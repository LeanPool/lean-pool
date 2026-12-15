/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface

/-! # Actual corner masks realizing equal local measure values -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Any two neighbour bits have a mask avoiding the observer's own label,
including either missing-neighbour boundary. -/
theorem exists_certification_neighbour_bit_mask {N : ℕ} (j : Fin N) (l q : Bool) :
    ∃ T : Finset (Fin N), T ⊆ Finset.univ.erase j ∧
      (∀ i, i ⋖ j → (i ∈ T ↔ l = true)) ∧
      (∀ i, j ⋖ i → (i ∈ T ↔ q = true)) := by
  classical
  let T := Finset.univ.filter (fun i : Fin N => (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ q = true))
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
    intro heq
    subst i
    rcases (Finset.mem_filter.mp hi).2 with h | h
    · exact lt_irrefl j h.1.lt
    · exact lt_irrefl j h.1.lt
  · intro i hij
    constructor
    · intro hi
      rcases (Finset.mem_filter.mp hi).2 with h | h
      · exact h.2
      · exact False.elim (lt_asymm hij.lt h.1.lt)
    · intro hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl ⟨hij, hl⟩⟩
  · intro i hji
    constructor
    · intro hi
      rcases (Finset.mem_filter.mp hi).2 with h | h
      · exact False.elim (lt_asymm hji.lt h.1.lt)
      · exact h.2
    · intro hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr ⟨hji, hq⟩⟩

/-- Equal values with the same positive actual period give corner masks
whose periodic body lengths agree. No whole-word or minimizing-witness
uniqueness is used. -/
theorem exists_rank_corner_masks_of_equal_measures {m n N M : ℕ}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    (i : Fin N) (j : Fin M) (hperiod : lengths i = otherLengths j)
    (l own q l' own' q' : Bool) (hvalue : cost i l own q = otherCost j l' own' q') :
    ∃ S : Finset (Fin N), ∃ T : Finset (Fin M),
      S ⊆ Finset.univ.erase i ∧ T ⊆ Finset.univ.erase j ∧
      (∀ k, k ⋖ i → (k ∈ S ↔ l = true)) ∧
      (∀ k, i ⋖ k → (k ∈ S ↔ q = true)) ∧
      (∀ k, k ⋖ j → (k ∈ T ↔ l' = true)) ∧
      (∀ k, j ⋖ k → (k ∈ T ↔ q' = true)) ∧
      (signedOcc (if own then insert i S else S) i).2.1.length =
        (otherSignedOcc (if own' then insert j T else T) j).2.1.length := by
  obtain ⟨S, hS, hSL, hSR⟩ := exists_certification_neighbour_bit_mask i l q
  obtain ⟨T, hT, hTL, hTR⟩ := exists_certification_neighbour_bit_mask j l' q'
  have hold := hTables.represents i own S l q hS hSL hSR
  have hnew := hOtherTables.represents j own' T l' q' hT hTL hTR
  have hratio := hold.trans (hvalue.trans hnew.symm)
  rw [← hperiod] at hratio
  have hden : (lengths i : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (hTables.period_pos i))
  have hlength := (div_left_inj₀ hden).mp hratio
  exact ⟨S, T, hS, hT, hSL, hSR, hTL, hTR, Nat.cast_injective hlength⟩

end BurnsideX.Proof
