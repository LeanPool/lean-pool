/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords

/-! # Essential interaction from actual two-label body lengths -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hSigned

/-- On an actual other-label face, the own bit and core are unchanged and
one outside cap is fixed. Thus a cap-length change is equivalent to a body-
length change. This removes dependence on the absolute chosen core position. -/
theorem rank_certification_cap_change_iff_body_change_at_insert
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hji : j ≠ i) :
    ((signedLeft T j).length ≠ (signedLeft (insert i T) j).length ∨
      (signedRight T j).length ≠ (signedRight (insert i T) j).length) ↔
      (signedOcc T j).2.1.length ≠ (signedOcc (insert i T) j).2.1.length := by
  classical
  have hbit : (if j ∈ insert i T then true else false) = (if j ∈ T then true else false) := by
    simp only [Finset.mem_insert, hji, false_or]
  have hOld := congrArg List.length (hSigned.core_decomposition T j)
  have hNew := congrArg List.length (hSigned.core_decomposition (insert i T) j)
  simp only [List.length_append, hbit] at hOld hNew
  have hface := hSigned.face T i hi j hji
  rcases lt_or_gt_of_ne hji with hbefore | hafter
  · have hfixed := congrArg List.length (hface.before_context hbefore).2
    constructor
    · intro hcap heq
      rcases hcap with hleft | hright
      · exact hleft hfixed.symm
      · apply hright
        omega
    · intro hbody
      by_contra hnot
      simp only [not_or, not_not] at hnot
      apply hbody
      omega
  · have hfixed := congrArg List.length (hface.after_context hafter).2
    constructor
    · intro hcap heq
      rcases hcap with hleft | hright
      · apply hleft
        omega
      · exact hright hfixed.symm
    · intro hbody
      by_contra hnot
      simp only [not_or, not_not] at hnot
      apply hbody
      omega

/-- The same criterion for the actual toggle in either direction. Only a
forward unprocessed face is used; the reverse direction is that SAME face. -/
theorem rank_certification_cap_change_iff_body_change_at_toggle
    (T : Finset (Fin N)) (i j : Fin N) (hji : j ≠ i) :
    ((signedLeft T j).length ≠
        (signedLeft (if i ∈ T then T.erase i else insert i T) j).length ∨
      (signedRight T j).length ≠
        (signedRight (if i ∈ T then T.erase i else insert i T) j).length) ↔
      (signedOcc T j).2.1.length ≠
        (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length := by
  classical
  by_cases hi : i ∈ T
  · have h := rank_certification_cap_change_iff_body_change_at_insert hSigned (T.erase i) i j
      (Finset.notMem_erase i T) hji
    simpa only [hi, ite_true, Finset.insert_erase hi, ne_comm] using h
  · simpa only [hi, ite_false] using
      rank_certification_cap_change_iff_body_change_at_insert hSigned T i j hi hji

/-- The actual OR interaction policy depends only on the two-label body
lengths. Transporting the positioned words therefore transports interaction
without aligning independently chosen protected cores or their absolute caps. -/
theorem rank_winner_interaction_iff_body_change
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight) (i j : Fin N) :
    interacts i j ↔ i ≠ j ∧ ∃ T : Finset (Fin N), T ⊆ {i, j} ∧
      ((signedOcc T j).2.1.length ≠
          (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length ∨
        (signedOcc T i).2.1.length ≠
          (signedOcc (if j ∈ T then T.erase j else insert j T) i).2.1.length) := by
  rw [hPolicy.interaction i j]
  constructor
  · rintro ⟨hne, T, hT, hchange⟩
    refine ⟨hne, T, hT, ?_⟩
    rcases hchange with hj | hi
    · exact Or.inl ((rank_certification_cap_change_iff_body_change_at_toggle hSigned T i j
        hne.symm).mp hj)
    · exact Or.inr ((rank_certification_cap_change_iff_body_change_at_toggle hSigned T j i hne).mp
        hi)
  · rintro ⟨hne, T, hT, hchange⟩
    refine ⟨hne, T, hT, ?_⟩
    rcases hchange with hj | hi
    · exact Or.inl ((rank_certification_cap_change_iff_body_change_at_toggle hSigned T i j
        hne.symm).mpr hj)
    · exact Or.inr ((rank_certification_cap_change_iff_body_change_at_toggle hSigned T j i
        hne).mpr hi)

end

end BurnsideX.Proof
