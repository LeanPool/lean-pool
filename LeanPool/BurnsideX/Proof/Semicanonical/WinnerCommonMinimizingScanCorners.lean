/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CommonRightAdmissibleValues
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCornerMasks
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonCubeInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRunInversion

/-! # Directional certified-scan transport across the actual common cube -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: lift each minimizing admissible directional scan to corners with
the same periodic body length in the two supplied cubes. The new directional bit
is admissible, and both masks retain their actual neighbour bits. Independent
turns may change the outer prefix and suffix, which are not compared here. -/
theorem exists_rank_common_minimizing_scan_corner_lifts (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s ((n : ℚ) - 123) A)
    (hsmallB : ¬HasLargeRankPower n s ((n : ℚ) - 123) B)
    (_hsource : A = B ∨ IsRankTurnAtLeast n s 15 A B) (N M : ℕ)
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
          otherAllowedRight otherMinimum otherCorners)
    (K : ℕ) (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (baseNew : Finset (Fin M))
    (hComparison : RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords signedOcc
        otherSignedOcc signedRoots otherSignedRoots
      lengths otherLengths cost otherCost oldIndex newIndex baseNew)
    (j : Fin K)
    (reference : Bool × Bool)
    (hreferenceLeft : ∀ i, i ⋖ newIndex j → (i ∈ baseNew ↔ reference.1 = true))
    (hreferenceRight : ∀ i, newIndex j ⋖ i → (i ∈ baseNew ↔ reference.2 = true)) :
    ∀ own : Bool,
      (∀ l : Bool, allowedLeft (oldIndex j) l →
        (∀ l' : Bool, allowedLeft (oldIndex j) l' →
          cost (oldIndex j) l own false ≤ cost (oldIndex j) l' own false) →
        ∃ (l' : Bool) (oldMask : Finset (Fin N)) (newMask : Finset (Fin M)),
          otherAllowedLeft (newIndex j) l' ∧
          oldMask ⊆ Finset.univ.erase (oldIndex j) ∧
          newMask ⊆ Finset.univ.erase (newIndex j) ∧
          (∀ i, i ⋖ oldIndex j → (i ∈ oldMask ↔ l = true)) ∧
          (∀ i, oldIndex j ⋖ i → (i ∈ oldMask ↔ false = true)) ∧
          (∀ i, i ⋖ newIndex j → (i ∈ newMask ↔ l' = true)) ∧
          (∀ i, newIndex j ⋖ i → (i ∈ newMask ↔ reference.2 = true)) ∧
          (signedOcc (if own then insert (oldIndex j) oldMask else oldMask) (oldIndex
              j)).2.1.length =
            (otherSignedOcc (if (if newIndex j ∈ baseNew then !own else own)
              then insert (newIndex j) newMask else newMask) (newIndex j)).2.1.length) ∧
      (∀ q : Bool, allowedRight (oldIndex j) q →
        (∀ q' : Bool, allowedRight (oldIndex j) q' →
          cost (oldIndex j) false own q ≤ cost (oldIndex j) false own q') →
        ∃ (q' : Bool) (oldMask : Finset (Fin N)) (newMask : Finset (Fin M)),
          otherAllowedRight (newIndex j) q' ∧
          oldMask ⊆ Finset.univ.erase (oldIndex j) ∧
          newMask ⊆ Finset.univ.erase (newIndex j) ∧
          (∀ i, i ⋖ oldIndex j → (i ∈ oldMask ↔ false = true)) ∧
          (∀ i, oldIndex j ⋖ i → (i ∈ oldMask ↔ q = true)) ∧
          (∀ i, i ⋖ newIndex j → (i ∈ newMask ↔ reference.1 = true)) ∧
          (∀ i, newIndex j ⋖ i → (i ∈ newMask ↔ q' = true)) ∧
          (signedOcc (if own then insert (oldIndex j) oldMask else oldMask) (oldIndex
              j)).2.1.length =
            (otherSignedOcc (if (if newIndex j ∈ baseNew then !own else own)
              then insert (newIndex j) newMask else newMask) (newIndex j)).2.1.length) := by
  classical
  have hright (own q : Bool) (hq : allowedRight (oldIndex j) q) :
      ∃ q', otherAllowedRight (newIndex j) q' ∧
        otherCost (newIndex j) reference.1
          (if newIndex j ∈ baseNew then !own else own) q' =
            cost (oldIndex j) false own q :=
    exists_rank_common_right_admissible_row_value m n s N M hbound A B
      (hData := hData) (hOtherData := hOtherData) (hComparison := hComparison)
      (j := j) (reference := reference)
      (hreferenceLeft := hreferenceLeft) (hreferenceRight := hreferenceRight) own q hq
  have hInvData := rank_winner_comparison_data_inv m n hm hn hbound s hs
    triangles hprev A hA hsmallA N (hData := hData)
  have hInvOtherData := rank_winner_comparison_data_inv m n hm hn hbound s hs
    triangles hprev B hB hsmallB M (hData := hOtherData)
  have hInvComparison := rank_winner_marked_cube_comparison_inv hComparison
  have hcover (i k : Fin M) : i ⋖ k ↔ k.rev ⋖ i.rev := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq,
      Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    change i.val + 1 = k.val ↔ M - (k.val + 1) + 1 = M - (i.val + 1)
    have hi := i.isLt
    have hk := k.isLt
    omega
  have hmem (T : Finset (Fin M)) (i : Fin M) :
      i.rev ∈ T.image Fin.rev ↔ i ∈ T :=
    Fin.rev_injective.mem_finset_image
  have hInvLeft (i : Fin M) (hi : i ⋖ (newIndex j).rev) :
      i ∈ baseNew.image Fin.rev ↔ reference.2 = true := by
    have hi' : newIndex j ⋖ i.rev := by
      simpa only [Fin.rev_rev] using (hcover i (newIndex j).rev).mp hi
    simpa only [Fin.rev_rev] using
      (hmem baseNew i.rev).trans (hreferenceRight i.rev hi')
  have hInvRight (i : Fin M) (hi : (newIndex j).rev ⋖ i) :
      i ∈ baseNew.image Fin.rev ↔ reference.1 = true := by
    have hi' : i.rev ⋖ newIndex j := by
      simpa only [Fin.rev_rev] using (hcover (newIndex j).rev i).mp hi
    simpa only [Fin.rev_rev] using
      (hmem baseNew i.rev).trans (hreferenceLeft i.rev hi')
  have hleft (own l : Bool) (hl : allowedLeft (oldIndex j) l) :
      ∃ l', otherAllowedLeft (newIndex j) l' ∧
        otherCost (newIndex j) l'
          (if newIndex j ∈ baseNew then !own else own) reference.2 =
            cost (oldIndex j) l own false := by
    obtain ⟨l', hl', hvalue⟩ := exists_rank_common_right_admissible_row_value
      m n s N M hbound A⁻¹ B⁻¹
      (hData := hInvData) (hOtherData := hInvOtherData)
      (hComparison := hInvComparison) (j := j.rev)
      (reference := (reference.2, reference.1))
      (hreferenceLeft := by simpa only [Fin.rev_rev] using hInvLeft)
      (hreferenceRight := by simpa only [Fin.rev_rev] using hInvRight)
      own l (by simpa only [Fin.rev_rev] using hl)
    exact ⟨l', by simpa only [Fin.rev_rev] using hl',
      by simpa only [Fin.rev_rev, hmem] using hvalue⟩
  intro own
  constructor
  · intro l hl _hmin
    obtain ⟨l', hl', hvalue⟩ := hleft own l hl
    obtain ⟨S, T, hS, hT, hSL, hSR, hTL, hTR, hbody⟩ :=
      exists_rank_corner_masks_of_equal_measures hData.tables hOtherData.tables
        (oldIndex j) (newIndex j) (hComparison.periods j)
        l own false l' (if newIndex j ∈ baseNew then !own else own) reference.2 hvalue.symm
    exact ⟨l', S, T, hl', hS, hT, hSL, hSR, hTL, hTR, hbody⟩
  · intro q hq _hmin
    obtain ⟨q', hq', hvalue⟩ := hright own q hq
    obtain ⟨S, T, hS, hT, hSL, hSR, hTL, hTR, hbody⟩ :=
      exists_rank_corner_masks_of_equal_measures hData.tables hOtherData.tables
        (oldIndex j) (newIndex j) (hComparison.periods j)
        false own q reference.1 (if newIndex j ∈ baseNew then !own else own) q' hvalue.symm
    exact ⟨q', S, T, hq', hS, hT, hSL, hSR, hTL, hTR, hbody⟩

end BurnsideX.Proof
