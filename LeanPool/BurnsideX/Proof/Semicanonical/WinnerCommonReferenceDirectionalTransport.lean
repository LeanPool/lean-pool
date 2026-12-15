/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonMinimizingScanCorners

/-! # Directional certified-scan transport across the actual common cube -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Higher, actual-reference scan transport: retain one actual common reference row, then transport
the
minimum certified cost difference on each side. This owes the fixed scan
sequence, the base-bit change, and the inserted or deleted terminal marginal
labels. Both new directional choices must be admissible. The original and
opposite profiles use the SAME reference corner; no full minimum-value
equality or selected-corner identification is assumed. -/
theorem rank_common_directional_minima_transport_at_actual_reference (m n : ℕ) (hm : 2 ≤ m)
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
    (j : Fin K)
    (reference : Bool × Bool)
    (hreferenceLeft : ∀ i, i ⋖ newIndex j → (i ∈ baseNew ↔ reference.1 = true))
    (hreferenceRight : ∀ i, newIndex j ⋖ i → (i ∈ baseNew ↔ reference.2 = true)) :
    ∀ own : Bool,
      (∀ l : Bool, allowedLeft (oldIndex j) l →
        (∀ l' : Bool, allowedLeft (oldIndex j) l' →
          cost (oldIndex j) l own false ≤ cost (oldIndex j) l' own false) →
        ∃ l' : Bool, otherAllowedLeft (newIndex j) l' ∧
          otherCost (newIndex j) l' (if newIndex j ∈ baseNew then !own else own) reference.2 -
            otherCost (newIndex j) reference.1 (if newIndex j ∈ baseNew then !own else own)
                reference.2 =
          cost (oldIndex j) l own false - cost (oldIndex j) false own false) ∧
      (∀ q : Bool, allowedRight (oldIndex j) q →
        (∀ q' : Bool, allowedRight (oldIndex j) q' →
          cost (oldIndex j) false own q ≤ cost (oldIndex j) false own q') →
        ∃ q' : Bool, otherAllowedRight (newIndex j) q' ∧
          otherCost (newIndex j) reference.1 (if newIndex j ∈ baseNew then !own else own) q' -
            otherCost (newIndex j) reference.1 (if newIndex j ∈ baseNew then !own else own)
                reference.2 =
          cost (oldIndex j) false own q - cost (oldIndex j) false own false) := by
  classical
  have hcorners := exists_rank_common_minimizing_scan_corner_lifts m n hm hn hbound s hs
    triangles hprev A B hA hB hsmallA hsmallB hsource N M
    (hData := hData) (hOtherData := hOtherData) (hComparison := hComparison)
    (j := j) (reference := reference)
    (hreferenceLeft := hreferenceLeft) (hreferenceRight := hreferenceRight)
  have hmarks : ∀ own : Bool, signedOcc (if own then {oldIndex j} else ∅) (oldIndex j) =
      otherSignedOcc (baseNew ∆ (if own then {newIndex j} else ∅)) (newIndex j) := by
    intro own
    have h := hComparison.marks (if own then {j} else ∅) j
    cases own <;> simpa only [Bool.false_eq_true, ite_false, ite_true,
      Finset.image_empty, Finset.image_singleton] using h
  have href := rank_common_reference_value_at_row hData.tables hOtherData.tables
    (oldIndex j) (newIndex j) baseNew (hComparison.periods j) hmarks
    reference hreferenceLeft hreferenceRight
  intro own
  constructor
  · intro l hl hmin
    obtain ⟨l', oldMask, newMask, hl', holdMask, hnewMask, holdL, holdR, hnewL, hnewR, hmark⟩ :=
      (hcorners own).1 l hl hmin
    have hold := hData.tables.represents (oldIndex j) own oldMask l false holdMask holdL holdR
    have hnew := hOtherData.tables.represents (newIndex j)
      (if newIndex j ∈ baseNew then !own else own) newMask l' reference.2 hnewMask hnewL hnewR
    have hvalue : otherCost (newIndex j) l' (if newIndex j ∈ baseNew then !own else own)
        reference.2 =
        cost (oldIndex j) l own false := by
      rw [← hnew, ← hmark, ← hComparison.periods j]
      exact hold
    exact ⟨l', hl', by rw [hvalue, href own]⟩
  · intro q hq hmin
    obtain ⟨q', oldMask, newMask, hq', holdMask, hnewMask, holdL, holdR, hnewL, hnewR, hmark⟩ :=
      (hcorners own).2 q hq hmin
    have hold := hData.tables.represents (oldIndex j) own oldMask false q holdMask holdL holdR
    have hnew := hOtherData.tables.represents (newIndex j)
      (if newIndex j ∈ baseNew then !own else own) newMask reference.1 q' hnewMask hnewL hnewR
    have hvalue : otherCost (newIndex j) reference.1 (if newIndex j ∈ baseNew then !own else own)
        q' =
        cost (oldIndex j) false own q := by
      rw [← hnew, ← hmark, ← hComparison.periods j]
      exact hold
    exact ⟨q', hq', by rw [hvalue, href own]⟩

end BurnsideX.Proof
