/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness

/-! # Actual occurrence transport across either direction of a signed toggle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every other-label toggle transports the prescribed full signed
occurrence data, including its protected core and caps. An erased face is
the reverse of the proved inserted face; its destination properties come
from the existing signed side at that corner. -/
theorem rank_certification_signed_toggle_transport
    {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j) :
    RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j)
      (words (if i ∈ T then T.erase i else insert i T))
      (signedOcc T j) (signedRoots T j) (sideCores j (if j ∈ T then true else false))
      (signedLeft T j) (signedRight T j)
      (signedOcc (if i ∈ T then T.erase i else insert i T) j)
      (signedRoots (if i ∈ T then T.erase i else insert i T) j)
      (signedLeft (if i ∈ T then T.erase i else insert i T) j)
      (signedRight (if i ∈ T then T.erase i else insert i T) j) := by
  by_cases hi : i ∈ T
  · simp only [ite_eq_left hi]
    have hindex : insert i (T.erase i) = T := Finset.insert_erase hi
    have hface := hSigned.face (T.erase i) i (Finset.notMem_erase i T) j hne.symm
    rw [hindex] at hface
    have hmem : j ∈ T.erase i ↔ j ∈ T := by
      constructor
      · exact Finset.mem_of_mem_erase
      · intro hj
        exact Finset.mem_erase.mpr ⟨hne.symm, hj⟩
    have hside := hSigned.side (T.erase i) j
    exact {
      maximal := hside.maximal
      relator := hside.relator
      fractional := hside.fractional
      period_length := hside.period_length
      core_decomposition := by simpa only [hmem] using hSigned.core_decomposition (T.erase i) j
      before_context := fun hji =>
        ⟨((hface.before_context hji).1).symm, ((hface.before_context hji).2).symm⟩
      after_context := fun hij =>
        ⟨((hface.after_context hij).1).symm, ((hface.after_context hij).2).symm⟩
      noninteracting := fun hnot =>
        ⟨((hface.noninteracting hnot).1).symm, ((hface.noninteracting hnot).2.1).symm,
          ((hface.noninteracting hnot).2.2.1).symm, ((hface.noninteracting hnot).2.2.2).symm⟩
      length_lower_change := hface.length_upper_change
      length_upper_change := hface.length_lower_change }
  · simpa only [ite_eq_right hi] using hSigned.face T i hi j hne.symm

end BurnsideX.Proof
