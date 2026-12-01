/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonAdmissibleTransport

/-! # Admissible profile witnesses across a marked source comparison -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Higher: transport an actual admissible witness attaining each old
minimum value to the other run, and conversely, after the actual base-bit flip.
Inserted/deleted marginal labels and the fixed certification sequence remain
part of the construction. No equality of selected minimizing corners or of
physical tied frames is asserted. Minimality gives equality of values later. -/
theorem exists_rank_common_admissible_minimum_witnesses (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s ((n : ℚ) - 123) A)
    (hsmallB : ¬HasLargeRankPower n s ((n : ℚ) - 123) B)
    (hsource : A = B ∨ IsRankTurnAtLeast n s 15 A B) (N M : ℕ)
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
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool)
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
    (otherCorners : Fin M → Bool → Finset (Fin M)) (otherChoice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n s M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    (K : ℕ) (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (baseNew : Finset (Fin M))
    (hComparison : RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords signedOcc
        otherSignedOcc signedRoots otherSignedRoots
      lengths otherLengths cost otherCost oldIndex newIndex baseNew)
    (j : Fin K) :
    ∀ own : Bool,
      (∃ p : Bool × Bool,
        (otherAllowedLeft (newIndex j) p.1 ∧ otherAllowedRight (newIndex j) p.2) ∧
        otherCost (newIndex j) p.1 (if newIndex j ∈ baseNew then !own else own) p.2 =
          cost (oldIndex j) (minimum (oldIndex j) own).1 own (minimum (oldIndex j) own).2) ∧
      (∃ q : Bool × Bool,
        (allowedLeft (oldIndex j) q.1 ∧ allowedRight (oldIndex j) q.2) ∧
        cost (oldIndex j) q.1 own q.2 =
          otherCost (newIndex j)
            (otherMinimum (newIndex j) (if newIndex j ∈ baseNew then !own else own)).1
            (if newIndex j ∈ baseNew then !own else own)
            (otherMinimum (newIndex j) (if newIndex j ∈ baseNew then !own else own)).2) := by
  classical
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hsourceBack : B = A ∨ IsRankTurnAtLeast n s 15 B A := by
    rcases hsource with heq | hturn
    · exact Or.inl heq.symm
    · apply Or.inr
      apply IsRankTurnAtLeast.inverse_of_upper_bound m n hm hn hbound s (by omega)
        hcores ((n : ℚ) - 123) ?_ A B hturn hsmallA
      rw [Nat.cast_sub (show 46 ≤ n by omega), Nat.cast_ofNat]
      linarith
  obtain ⟨baseOld, hBack, hBase⟩ := hComparison.symm
  intro own
  obtain ⟨p, hp, hpval⟩ := exists_rank_common_minimizing_row_transport
    m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft
      familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum
      corners
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
          otherFamilyLeft
      otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft
          otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum
      otherCorners
      hRun.toRankWinnerComparisonDataHypotheses hOtherRun.toRankWinnerComparisonDataHypotheses
      K oldIndex newIndex baseNew hComparison j own (minimum (oldIndex j) own)
      (hRun.minimum_allowed (oldIndex j) own)
      (hRun.minimum_le (oldIndex j) own)
  obtain ⟨q, hq, hqval⟩ := exists_rank_common_minimizing_row_transport
    m n hm hn hbound s hs triangles hprev B A hB hA hsmallB hsmallA hsourceBack M N
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
          otherFamilyLeft
      otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft
          otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum
      otherCorners
      lengths cores coreRoots words familyOcc familyRoots familyLeft
      familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum
      corners
      hOtherRun.toRankWinnerComparisonDataHypotheses hRun.toRankWinnerComparisonDataHypotheses
      K newIndex oldIndex baseOld hBack j
      (if newIndex j ∈ baseNew then !own else own)
      (otherMinimum (newIndex j) (if newIndex j ∈ baseNew then !own else own))
      (hOtherRun.minimum_allowed (newIndex j) (if newIndex j ∈ baseNew then !own else own))
      (hOtherRun.minimum_le (newIndex j) (if newIndex j ∈ baseNew then !own else own))
  have hOwnBack :
      (if oldIndex j ∈ baseOld then !(if newIndex j ∈ baseNew then !own else own)
        else (if newIndex j ∈ baseNew then !own else own)) = own := by
    by_cases hnew : newIndex j ∈ baseNew
    · have hold := (hBase j).mpr hnew
      cases own <;> simp only [hold, hnew, ↓reduceIte, Bool.not_true, Bool.not_false]
    · have hold : oldIndex j ∉ baseOld := fun h => hnew ((hBase j).mp h)
      simp only [hold, hnew, ↓reduceIte]
  exact ⟨⟨p, hp, hpval⟩, ⟨q, hq, by simpa only [hOwnBack] using hqval⟩⟩

end BurnsideX.Proof
