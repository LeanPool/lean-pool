/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface

/-! # The actual common reference row of two matched own-label faces -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Read the two neighbour bits from an actual mask. The same reference
row represents both choices of the label's own bit, including a missing
neighbour, where the table axis is constant. -/
theorem exists_rank_certification_mask_reference_row {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (T : Finset (Fin N)) (j : Fin N) :
    ∃ reference : Bool × Bool,
      (∀ i, i ⋖ j → (i ∈ T ↔ reference.1 = true)) ∧
      (∀ i, j ⋖ i → (i ∈ T ↔ reference.2 = true)) ∧
      ∀ own : Bool,
        ((signedOcc (if own then insert j (T.erase j) else T.erase j) j).2.1.length : ℚ) /
          (lengths j : ℚ) = cost j reference.1 own reference.2 := by
  classical
  let l : Bool := if ∃ i, i ⋖ j ∧ i ∈ T then true else false
  let q : Bool := if ∃ i, j ⋖ i ∧ i ∈ T then true else false
  have hleft : ∀ i, i ⋖ j → (i ∈ T ↔ l = true) := by
    intro i hij
    by_cases h : ∃ k, k ⋖ j ∧ k ∈ T
    · obtain ⟨k, hkj, hk⟩ := h
      have hik : i = k := hij.unique_left hkj
      have hi : i ∈ T := by simpa only [hik] using hk
      have hex : ∃ k, k ⋖ j ∧ k ∈ T := ⟨k, hkj, hk⟩
      simp only [l, ite_eq_left hex, hi]
    · have hi : i ∉ T := fun hi => h ⟨i, hij, hi⟩
      simp only [l, ite_eq_right h, hi, Bool.false_eq_true]
  have hright : ∀ i, j ⋖ i → (i ∈ T ↔ q = true) := by
    intro i hji
    by_cases h : ∃ k, j ⋖ k ∧ k ∈ T
    · obtain ⟨k, hjk, hk⟩ := h
      have hik : i = k := hji.unique_right hjk
      have hi : i ∈ T := by simpa only [hik] using hk
      have hex : ∃ k, j ⋖ k ∧ k ∈ T := ⟨k, hjk, hk⟩
      simp only [q, ite_eq_left hex, hi]
    · have hi : i ∉ T := fun hi => h ⟨i, hji, hi⟩
      simp only [q, ite_eq_right h, hi, Bool.false_eq_true]
  refine ⟨(l, q), hleft, hright, ?_⟩
  intro own
  apply hTables.represents
  · intro i hi
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩
  · intro i hij
    constructor
    · intro hi
      exact (hleft i hij).mp (Finset.mem_erase.mp hi).2
    · intro hbit
      exact Finset.mem_erase.mpr ⟨ne_of_lt hij.lt, (hleft i hij).mpr hbit⟩
  · intro i hji
    constructor
    · intro hi
      exact (hright i hji).mp (Finset.mem_erase.mp hi).2
    · intro hbit
      exact Finset.mem_erase.mpr ⟨ne_of_gt hji.lt, (hright i hji).mpr hbit⟩

/-- Matching the actual own-label faces fixes one reference row for both
orientations. No admissible-minimum or physical tied-cut statement is used. -/
theorem exists_common_reference_row_of_marked_face {m n N M : ℕ}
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
    (i : Fin N) (j : Fin M) (base : Finset (Fin M))
    (hperiod : lengths i = otherLengths j)
    (hmarks : ∀ own : Bool, signedOcc (if own then {i} else ∅) i =
      otherSignedOcc (base ∆ (if own then {j} else ∅)) j) :
    ∃ reference : Bool × Bool,
      (∀ k, k ⋖ j → (k ∈ base ↔ reference.1 = true)) ∧
      (∀ k, j ⋖ k → (k ∈ base ↔ reference.2 = true)) ∧
      ∀ own : Bool,
        otherCost j reference.1 (if j ∈ base then !own else own) reference.2 =
          cost i false own false := by
  classical
  obtain ⟨reference, hleft, hright, hrow⟩ :=
    exists_rank_certification_mask_reference_row hOtherTables base j
  refine ⟨reference, hleft, hright, ?_⟩
  intro own
  have hmask : base ∆ (if own then {j} else ∅) =
      if (if j ∈ base then !own else own) then insert j (base.erase j) else base.erase j := by
    apply Finset.ext
    intro k
    cases own <;> by_cases hj : j ∈ base <;> by_cases hk : k = j <;>
      simp [Finset.mem_symmDiff, hj, hk, Finset.erase_eq_of_notMem]
  have hold := hTables.represents i own ∅ false false (Finset.empty_subset _)
    (by intro k _; simp only [Finset.notMem_empty, Bool.false_eq_true])
    (by intro k _; simp only [Finset.notMem_empty, Bool.false_eq_true])
  have hhold : cost i false own false =
      ((signedOcc (if own then {i} else ∅) i).2.1.length : ℚ) / (lengths i : ℚ) := by
    simpa only [Finset.insert_empty] using hold.symm
  calc
    _ = ((otherSignedOcc (base ∆ (if own then {j} else ∅)) j).2.1.length : ℚ) /
        (otherLengths j : ℚ) := by
      rw [hmask]
      exact (hrow (if j ∈ base then !own else own)).symm
    _ = ((signedOcc (if own then {i} else ∅) i).2.1.length : ℚ) / (lengths i : ℚ) := by
      rw [← hmarks own, hperiod]
    _ = _ := hhold.symm

end BurnsideX.Proof
