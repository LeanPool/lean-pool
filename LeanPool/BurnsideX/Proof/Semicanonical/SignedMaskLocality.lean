/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSignedCosts

/-! # One-face bounds and locality for arbitrary signed-family masks -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hSigned

omit [DecidableRel E] in
/-- Flipping any OTHER label changes this actual side by fewer than 31
periods, in either direction, including when the flipped label is processed. -/
theorem rank_signed_side_toggle_length_bounds (T : Finset (Fin N)) (i j : Fin N)
    (hne : j ≠ i) :
    (signedOcc T j).2.1.length <
        (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length + 31 * lengths j ∧
      (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length <
        (signedOcc T j).2.1.length + 31 * lengths j := by
  classical
  by_cases hi : i ∈ T
  · have hface := hSigned.face (T.erase i) i (Finset.notMem_erase i T) j hne
    simpa only [ite_eq_left hi, Finset.insert_erase hi] using
      And.intro hface.length_upper_change hface.length_lower_change
  · have hface := hSigned.face T i hi j hne
    simpa only [ite_eq_right hi] using
      And.intro hface.length_lower_change hface.length_upper_change

omit [DecidableRel E] in
/-- Matching own and actual neighbour bits identifies the signed SIDE WORD.
Absolute occurrence contexts are not identified across different whole words. -/
theorem rank_signed_side_word_eq_of_matching_local_bits
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (S T : Finset (Fin N)) (j : Fin N) (hown : j ∈ S ↔ j ∈ T)
    (hlocal : ∀ k, E j k → (k ∈ S ↔ k ∈ T)) :
    (signedOcc S j).2.1 = (signedOcc T j).2.1 := by
  classical
  have hsubset (U : Finset (Fin N)) : U.erase j ⊆ Finset.univ.erase j := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩
  have hfilter : (S.erase j).filter (E j) = (T.erase j).filter (E j) := by
    apply Finset.ext
    intro k
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hne, hk⟩, hEk⟩
      exact ⟨⟨hne, (hlocal k hEk).mp hk⟩, hEk⟩
    · rintro ⟨⟨hne, hk⟩, hEk⟩
      exact ⟨⟨hne, (hlocal k hEk).mpr hk⟩, hEk⟩
  by_cases hjS : j ∈ S
  · have hjT : j ∈ T := hown.mp hjS
    have hS := rank_certification_signed_side_locality hSigned hE true j (S.erase j) (hsubset S)
    have hT := rank_certification_signed_side_locality hSigned hE true j (T.erase j) (hsubset T)
    rw [hfilter] at hS
    simpa only [ite_true, Finset.insert_erase hjS, Finset.insert_erase hjT] using
      hS.1.trans hT.1.symm
  · have hjT : j ∉ T := fun hj => hjS (hown.mpr hj)
    have hS := rank_certification_signed_side_locality hSigned hE false j (S.erase j) (hsubset S)
    have hT := rank_certification_signed_side_locality hSigned hE false j (T.erase j) (hsubset T)
    rw [hfilter] at hS
    simpa only [Bool.false_eq_true, ite_false,
      Finset.erase_eq_of_notMem hjS, Finset.erase_eq_of_notMem hjT] using hS.1.trans hT.1.symm

end

end BurnsideX.Proof
