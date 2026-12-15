/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.SignedComplementPair
public import LeanPool.BurnsideX.Proof.Turns.ComplementPairCutRecovery

/-! # The remaining own-face comparison with a processed supplied side -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: compare the actual forward and reverse diagrams when at least
one supplied side is processed. The upper bound belongs only to unprocessed
sides. Retain the actual inverse cuts even if the processed occurrence exceeds
one relator length; the unprocessed Type-2 uniqueness theorem alone does not
cover this case. -/
theorem rank_signed_complement_data_eq_of_processed_side {m n r N M : ℕ}
    {E : Fin N → Fin N → Prop} {otherE : Fin M → Fin M → Prop}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    (h : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hother : RankCertificationSignedFamilyHypotheses m n r M otherE otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots)
    (hupper : ∀ T i, i ∉ T → (familyOcc T i).2.1.length ≤
      (n - 46) * (familyRoots T i).toWord.length)
    (hotherUpper : ∀ T i, i ∉ T → (otherFamilyOcc T i).2.1.length ≤
      (n - 46) * (otherFamilyRoots T i).toWord.length)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (T : Finset (Fin N)) (S : Finset (Fin M)) (i : Fin N) (j : Fin M)
    (hword : words T = otherWords S)
    (hmark : signedOcc T i = otherSignedOcc S j)
    (hroot : signedRoots T i = otherSignedRoots S j)
    (hprocessed : i ∈ T ∨ j ∈ S) :
    signedOcc (if i ∈ T then T.erase i else insert i T) i =
        otherSignedOcc (if j ∈ S then S.erase j else insert j S) j ∧
      signedRoots (if i ∈ T then T.erase i else insert i T) i =
        otherSignedRoots (if j ∈ S then S.erase j else insert j S) j := by
  have hopposite :
      words (if i ∈ T then T.erase i else insert i T) =
        otherWords (if j ∈ S then S.erase j else insert j S) := by
    calc
      _ = rankCanonicalForm n (r - 1)
          (FreeGroup.mk (signedOcc T i).1 * (signedRoots T i ^ n)⁻¹ *
            FreeGroup.mk (signedOcc T i).2.1 * FreeGroup.mk (signedOcc T i).2.2) :=
        (h.side T i).output
      _ = rankCanonicalForm n (r - 1)
          (FreeGroup.mk (otherSignedOcc S j).1 * (otherSignedRoots S j ^ n)⁻¹ *
            FreeGroup.mk (otherSignedOcc S j).2.1 * FreeGroup.mk (otherSignedOcc S j).2.2) := by
        rw [hmark, hroot]
      _ = _ := (hother.side S j).output.symm
  by_cases hi : i ∈ T
  · have hpair := h.marked_complement_pair hupper T i hi
    have horig := (h.side (T.erase i) i).unprocessed (Finset.notMem_erase i T)
    by_cases hj : j ∈ S
    · have hotherPair := hother.marked_complement_pair hotherUpper S j hj
      have hotherOrig := (hother.side (S.erase j) j).unprocessed (Finset.notMem_erase j S)
      have hop : words (T.erase i) = otherWords (S.erase j) := by
        simpa only [ite_eq_left hi, ite_eq_left hj] using hopposite
      rw [← hop, ← hword, ← hmark, ← hroot] at hotherPair
      have heq := rank_marked_complement_pair_original_data_eq m n hm hn hbound r hr hprev
        (words (T.erase i)) (words T) (familyOcc (T.erase i) i)
        (otherFamilyOcc (S.erase j) j) (signedOcc T i)
        (familyRoots (T.erase i) i) (otherFamilyRoots (S.erase j) j) (signedRoots T i)
        hpair hotherPair
      simpa only [ite_eq_left hi, ite_eq_left hj, horig.1, horig.2,
        hotherOrig.1, hotherOrig.2] using heq
    · have hotherPair := hother.marked_complement_pair hotherUpper (insert j S) j
        (Finset.mem_insert_self j S)
      have hotherOrig := (hother.side S j).unprocessed hj
      have hop : words (T.erase i) = otherWords (insert j S) := by
        simpa only [ite_eq_left hi, ite_eq_right hj] using hopposite
      simp only [Finset.erase_insert hj] at hotherPair
      rw [← hotherOrig.1, ← hotherOrig.2, ← hword, ← hop, ← hmark, ← hroot] at hotherPair
      have heq := rank_marked_complement_pair_inverse_data_eq m n hm hn hbound r hr hprev
        (words (T.erase i)) (words T) (familyOcc (T.erase i) i)
        (signedOcc T i) (otherSignedOcc (insert j S) j)
        (familyRoots (T.erase i) i) (signedRoots T i) (otherSignedRoots (insert j S) j)
        hpair hotherPair
      simpa only [ite_eq_left hi, ite_eq_right hj, horig.1, horig.2] using heq
  · have hj : j ∈ S := hprocessed.resolve_left hi
    have hotherPair := hother.marked_complement_pair hotherUpper S j hj
    have hpair := h.marked_complement_pair hupper (insert i T) i (Finset.mem_insert_self i T)
    have horig := (h.side T i).unprocessed hi
    have hotherOrig := (hother.side (S.erase j) j).unprocessed (Finset.notMem_erase j S)
    have hop : words (insert i T) = otherWords (S.erase j) := by
      simpa only [ite_eq_right hi, ite_eq_left hj] using hopposite
    simp only [Finset.erase_insert hi] at hpair
    rw [← horig.1, ← horig.2, hword, hop, hmark, hroot] at hpair
    have heq := rank_marked_complement_pair_inverse_data_eq m n hm hn hbound r hr hprev
      (otherWords (S.erase j)) (otherWords S) (otherFamilyOcc (S.erase j) j)
      (otherSignedOcc S j) (signedOcc (insert i T) i)
      (otherFamilyRoots (S.erase j) j) (otherSignedRoots S j) (signedRoots (insert i T) i)
      hotherPair hpair
    simpa only [ite_eq_right hi, ite_eq_left hj, hotherOrig.1, hotherOrig.2] using
      And.intro heq.1.symm heq.2.symm

end BurnsideX.Proof
