/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMarginalSides
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationBaseFace
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCentralFaceCube

/-! # The common marked cube across an actual source turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: an actual source turn gives a common marked cube with one
base face. Retain the central inverse face, compare every surviving signed
corner and prove actual sub-78 rows for every born or deleted label. -/
theorem exists_rank_winner_common_marked_cube_of_turn (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s ((n : ℚ) - 123) A)
    (hsmallB : ¬HasLargeRankPower n s ((n : ℚ) - 123) B)
    (hsource : IsRankTurnAtLeast n s 15 A B) (N M : ℕ)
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
  have hprevCore : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  obtain ⟨i, hforward, _⟩ := exists_rank_certification_base_face_of_bounded_turn
    m n hm hn hbound s (by omega) hprevCore hData.family hsource hsmallA hsmallB
  have hside := hData.signed.side ({i} : Finset (Fin N)) i
  have hi : i ∈ ({i} : Finset (Fin N)) := Finset.mem_singleton_self i
  have hbudget := (hside.processed hi).1
  rw [Finset.erase_singleton] at hbudget
  have hupper := hData.original_upper i
  have hsplit : (n - 30) * lengths i = (n - 123) * lengths i + 93 * lengths i := by
    rw [← Nat.add_mul, show n - 123 + 93 = n - 30 by omega]
  have hlong : 78 * (signedRoots {i} i).toWord.length ≤ (signedOcc {i} i).2.1.length := by
    rw [hside.period_length]
    rw [hsplit] at hbudget
    omega
  have hmax : IsMaximalRankOccurrence n s B
      (signedOcc {i} i).1 (signedOcc {i} i).2.1 (signedOcc {i} i).2.2 := by
    rw [← hforward]
    exact hside.maximal
  obtain ⟨J, hperiod⟩ := hside.fractional
  obtain ⟨j, hj, _⟩ := exists_unique_rank_certification_label_index
    (by omega) hOtherData.family (signedOcc {i} i) (signedRoots {i} i) J
      hmax hside.relator hperiod hlong
  have htoggle : (if i ∈ ({i} : Finset (Fin N)) then ({i} : Finset (Fin N)).erase i
      else insert i {i}) = ∅ := by simp
  have hreturn : A = rankCanonicalForm n (s - 1)
      (FreeGroup.mk (signedOcc {i} i).1 * (signedRoots {i} i ^ n)⁻¹ *
        FreeGroup.mk (signedOcc {i} i).2.1 * FreeGroup.mk (signedOcc {i} i).2.2) := by
    simpa only [htoggle, hData.family.source] using hside.output
  have hjActive : j ∈ Finset.univ \ (∅ : Finset (Fin M)) := by simp
  have hotherFace : otherWords {j} = rankCanonicalForm n (s - 1)
      (FreeGroup.mk (otherFamilyOcc ∅ j).1 * (otherFamilyRoots ∅ j ^ n)⁻¹ *
        FreeGroup.mk (otherFamilyOcc ∅ j).2.1 * FreeGroup.mk (otherFamilyOcc ∅ j).2.2) := by
    simpa only [Finset.insert_empty] using (hOtherData.family.face ∅ j hjActive).2.1
  have hback : otherWords {j} = A := by
    rw [hj.1, hj.2] at hotherFace
    exact hotherFace.trans hreturn.symm
  obtain ⟨K, oldIndex, newIndex, hComparison⟩ :=
    exists_rank_winner_common_marked_cube_across_central_faces
      m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
          signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
          allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots
          otherWords otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc
          otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
          otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners hData hOtherData i j hforward hback
          hj.1.symm hj.2.symm
  exact ⟨K, oldIndex, newIndex, {j}, hComparison⟩

end BurnsideX.Proof
