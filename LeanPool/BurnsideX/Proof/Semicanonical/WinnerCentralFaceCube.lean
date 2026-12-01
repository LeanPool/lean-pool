/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCentralFaceExtension

/-! # One common marked cube across a specified actual inverse face -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Compare the two actual finite signed cubes across their specified
central inverse face. Its source and inverse labels, full marked occurrence
and aligned root are already identified. Transport all surviving corners and
prove an actual sub-78 row for each deleted/born label. The resulting common
enumeration must retain the inverse label in its prescribed singleton base. -/
theorem exists_rank_winner_common_marked_cube_across_central_faces (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s ((n : ℚ) - 123) A)
    (hsmallB : ¬HasLargeRankPower n s ((n : ℚ) - 123) B)
    (N M : ℕ)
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
    (i : Fin N) (j : Fin M)
    (hforward : words {i} = B) (hback : otherWords {j} = A)
    (hcentralMark : signedOcc {i} i = otherFamilyOcc ∅ j)
    (hcentralRoot : signedRoots {i} i = otherFamilyRoots ∅ j) :
    ∃ (K : ℕ) (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M),
      RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords signedOcc otherSignedOcc
          signedRoots otherSignedRoots
        lengths otherLengths cost otherCost oldIndex newIndex {j} := by
  classical
  have hperiod : lengths i = otherLengths j := by
    rw [← (hData.signed.side {i} i).period_length, hcentralRoot]
    exact (hOtherData.family.stage ∅).period_length j (by simp)
  have hbase : ∀ k ∈ ({i} : Finset (Fin N)),
      78 * lengths k ≤ (signedOcc {i} k).2.1.length := by
    intro k hk
    have hki : k = i := Finset.mem_singleton.mp hk
    subst k
    rw [hcentralMark, hperiod]
    exact (hOtherData.family.original_bounds j).1
  obtain ⟨K, oldIndex, newIndex, hold, hnew, hrange, hmap, hperiods, hmarg⟩ :=
    exists_rank_certification_eligible_label_enumeration (by omega : 16 ≤ n)
      hData.signed hData.tables {i} hbase (by
        simpa only [hforward] using hOtherData.family)
  have hcentral : ∃ k, oldIndex k = i ∧ newIndex k = j := by
    obtain ⟨k, hk⟩ := (hrange i).mpr (hbase i (Finset.mem_singleton_self i))
    refine ⟨k, hk, ?_⟩
    apply hOtherData.family.ordered.injective
    exact congrArg (fun t : List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool) => t.1.length)
      ((hmap k).1.trans (by rw [hk]; exact hcentralMark))
  obtain ⟨hwords, hmarks, hroots, hnewMarg⟩ :=
    rank_winner_central_survivors_extend_to_marked_cube m n hm hn hbound s hs triangles
      hprev A B hA hB hsmallA hsmallB N M lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight otherMinimum otherCorners hData hOtherData i j
      hforward hback hcentralMark hcentralRoot K oldIndex newIndex hold hnew hcentral hrange hmap
          hperiods
  refine ⟨K, oldIndex, newIndex, {
    old_order := hold
    new_order := hnew
    base_face := ?_
    corner_words := hwords
    marks := hmarks
    roots := hroots
    periods := hperiods
    old_marginal := hmarg
    new_marginal := hnewMarg }⟩
  obtain ⟨k, _, hk⟩ := hcentral
  exact Or.inr ⟨k, by rw [hk]⟩

end BurnsideX.Proof
