/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonDirectionalTransport
public import LeanPool.BurnsideX.ART.Semicanonical.DirectionalProfileMinima

/-! # Transport actual admissible profile values across a marked comparison -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: transport an actual admissible minimizing row value to an admissible
row of the SAME compared cube. Prove the certified-scan transport using the
fixed sequence, actual base-bit change and original-side control of every
inserted/deleted marginal label. The row must attain the admissible minimum;
no equality of selected corners or winner decisions is supplied. Equal scalar
rows alone do not establish feasibility. -/
theorem exists_rank_common_minimizing_row_transport (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
    (j : Fin K) :
    ∀ (own : Bool) (p : Bool × Bool),
      (allowedLeft (oldIndex j) p.1 ∧ allowedRight (oldIndex j) p.2) →
      (∀ q : Bool × Bool, allowedLeft (oldIndex j) q.1 ∧ allowedRight (oldIndex j) q.2 →
        cost (oldIndex j) p.1 own p.2 ≤ cost (oldIndex j) q.1 own q.2) →
      ∃ q : Bool × Bool,
        (otherAllowedLeft (newIndex j) q.1 ∧ otherAllowedRight (newIndex j) q.2) ∧
        otherCost (newIndex j) q.1 (if newIndex j ∈ baseNew then !own else own) q.2 =
          cost (oldIndex j) p.1 own p.2 := by
  obtain ⟨reference, htransport⟩ := exists_rank_common_certified_directional_minima_transport
    m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight otherMinimum otherCorners hData hOtherData
      K oldIndex newIndex baseNew hComparison j
  intro own p hp hmin
  have hsides := minimizing_rectangle_row_minimizes_each_side
    (fun l q => cost (oldIndex j) l own q) (hData.tables.rectangle (oldIndex j) own)
      (allowedLeft (oldIndex j)) (allowedRight (oldIndex j)) p hp hmin
  have h := htransport own
  exact rectangle_row_value_eq_of_directional_differences
    (fun l q => cost (oldIndex j) l own q)
    (fun l q => otherCost (newIndex j) l (if newIndex j ∈ baseNew then !own else own) q)
    (hData.tables.rectangle (oldIndex j) own)
    (hOtherData.tables.rectangle (newIndex j) (if newIndex j ∈ baseNew then !own else own))
    (otherAllowedLeft (newIndex j)) (otherAllowedRight (newIndex j)) p reference h.1
    (h.2.1 p.1 hp.1 hsides.1) (h.2.2 p.2 hp.2 hsides.2)

end BurnsideX.Proof
