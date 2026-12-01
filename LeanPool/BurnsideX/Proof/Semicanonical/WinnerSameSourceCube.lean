/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerSignedCubeComparison
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCompleteLabels
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMarkedCube
public import LeanPool.BurnsideX.Proof.Turns.MarkedCubeReindex

/-! # The full common marked cube for independently chosen runs of one source -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Complete ordered label correspondence and actual face uniqueness
identify the full cube, including all complementary marks, for two runs of
the same source. No labels are discarded in this case. -/
theorem exists_rank_winner_common_marked_cube_same_source (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s ((n : ℚ) - 123) A)
    (hsmallB : ¬HasLargeRankPower n s ((n : ℚ) - 123) B)
    (heq : A = B) (N M : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N))
    (otherLengths : Fin M → ℕ)
    (otherCores : Fin M → List (Fin m × Bool)) (otherCoreRoots : Fin M → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideCores : Fin M → Bool → List (Fin m × Bool))
    (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (otherInteracts : Fin M → Fin M → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (otherMinimum : Fin M → Bool → Bool × Bool)
    (otherCorners : Fin M → Bool → Finset (Fin M))
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hOtherData : RankWinnerComparisonDataHypotheses m n s M B otherLengths otherCores
        otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners) :
    ∃ (K : ℕ) (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
      (baseNew : Finset (Fin M)),
      RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords signedOcc otherSignedOcc
          signedRoots otherSignedRoots
      lengths otherLengths cost otherCost oldIndex newIndex baseNew := by
  classical
  subst B
  obtain ⟨f, horder, hsurj, hmap⟩ := exists_complete_certification_label_map
    (by omega : 16 ≤ n) hData.family hOtherData.family
  have hcube := rank_marked_turn_cubes_eq_of_initial_data (by omega : 16 ≤ n)
    (by omega : 0 < s) hData.family.marked_cube (hOtherData.family.marked_cube.reindex f horder)
    (by
      simpa only [Finset.image_empty] using hData.family.source.trans hOtherData.family.source.symm)
    (by intro j; simpa only [Finset.image_empty] using ⟨(hmap j).1.symm, (hmap j).2.1.symm⟩)
  have hsigned := rank_winner_signed_cube_eq_of_unprocessed_data m n hm hn hbound s hs
    triangles hprev A A hA hB hsmallA hsmallB (Or.inl rfl) N M
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
        signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
        allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
        otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc
        otherSignedRoots otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots
        otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
    hData hOtherData f horder (fun j => (hmap j).2.2.symm) hcube
  have hzero (T : Finset (Fin M)) : symmDiff (∅ : Finset (Fin M)) T = T := by
    ext k
    simp only [Finset.mem_symmDiff, Finset.notMem_empty, false_and, false_or,
      not_false_eq_true, and_true]
  refine ⟨N, id, f, ∅, {
    old_order := strictMono_id
    new_order := horder
    base_face := Or.inl rfl
    corner_words := ?_
    marks := ?_
    roots := ?_
    periods := fun j => (hmap j).2.2.symm
    old_marginal := ?_
    new_marginal := ?_ }⟩
  · intro T
    simpa only [Finset.image_id, hzero] using (hcube T).1
  · intro T j
    simpa only [Finset.image_id, hzero, id_eq] using (hsigned T j).1
  · intro T j
    simpa only [Finset.image_id, hzero, id_eq] using (hsigned T j).2
  · intro i hi
    exact False.elim (hi i rfl)
  · intro k hk
    obtain ⟨j, hj⟩ := hsurj k
    exact False.elim (hk j hj)

end BurnsideX.Proof
