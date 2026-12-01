/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CommonDataMinimumValues
public import LeanPool.BurnsideX.ART.Semicanonical.DirectionalMinimumDifferences

/-! # Actual directional minimum differences before physical cut transport -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- The selected full minima have the same left and right differences
about the actual common reference row, after the base-face own-bit change.
This is a scalar input to physical cut transport; it asserts no equality of
arbitrary correcting diagrams or their winding numbers. -/
theorem rank_winner_common_directional_minimum_differences (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool}
    {corners : Fin N → Bool → Finset (Fin N)}
    {otherLengths : Fin M → ℕ}
    {otherCores : Fin M → List (Fin m × Bool)} {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {otherInteracts : Fin M → Fin M → Prop}
    {otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop}
    {otherMinimum : Fin M → Bool → Bool × Bool}
    {otherCorners : Fin M → Bool → Finset (Fin M)}
    {hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners}
    {hOtherData : RankWinnerComparisonDataHypotheses m n s M B otherLengths otherCores
        otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners}
    {K : ℕ} {oldIndex : Fin K → Fin N} {newIndex : Fin K → Fin M}
    {baseNew : Finset (Fin M)}
    {hComparison : RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords signedOcc
        otherSignedOcc signedRoots otherSignedRoots
      lengths otherLengths cost otherCost oldIndex newIndex baseNew}
    {j : Fin K}
    {reference : Bool × Bool}
    (hreferenceLeft : ∀ i, i ⋖ newIndex j → (i ∈ baseNew ↔ reference.1 = true))
    (hreferenceRight : ∀ i, newIndex j ⋖ i → (i ∈ baseNew ↔ reference.2 = true)) :
    ∀ own : Bool,
      (otherCost (newIndex j)
          (otherMinimum (newIndex j) (if newIndex j ∈ baseNew then !own else own)).1
          (if newIndex j ∈ baseNew then !own else own) reference.2 -
        otherCost (newIndex j) reference.1
          (if newIndex j ∈ baseNew then !own else own) reference.2 =
        cost (oldIndex j) (minimum (oldIndex j) own).1 own false -
          cost (oldIndex j) false own false) ∧
      (otherCost (newIndex j) reference.1
          (if newIndex j ∈ baseNew then !own else own)
          (otherMinimum (newIndex j) (if newIndex j ∈ baseNew then !own else own)).2 -
        otherCost (newIndex j) reference.1
          (if newIndex j ∈ baseNew then !own else own) reference.2 =
        cost (oldIndex j) false own (minimum (oldIndex j) own).2 -
          cost (oldIndex j) false own false) := by
  classical
  have hvalues := rank_winner_common_data_minimum_values m n hm hn hbound s hs
    triangles hprev A B hA hB hsmallA hsmallB hsource N M
    (hData := hData) (hOtherData := hOtherData) (hComparison := hComparison) (j := j)
  have htransport := rank_common_directional_minima_transport_at_actual_reference
    m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M
    (hData := hData) (hOtherData := hOtherData) (hComparison := hComparison)
    (j := j) (reference := reference)
    (hreferenceLeft := hreferenceLeft) (hreferenceRight := hreferenceRight)
  have hmarks : ∀ b : Bool, signedOcc (if b then {oldIndex j} else ∅) (oldIndex j) =
      otherSignedOcc (baseNew ∆ (if b then {newIndex j} else ∅)) (newIndex j) := by
    intro b
    have h := hComparison.marks (if b then {j} else ∅) j
    cases b <;> simpa only [Bool.false_eq_true, ite_false, ite_true,
      Finset.image_empty, Finset.image_singleton] using h
  have href := rank_common_reference_value_at_row hData.tables hOtherData.tables
    (oldIndex j) (newIndex j) baseNew (hComparison.periods j) hmarks
    reference hreferenceLeft hreferenceRight
  intro own
  have holdAllowed := hData.minimum_allowed (oldIndex j) own
  have holdMin := minimizing_rectangle_row_minimizes_each_side
    (fun l q => cost (oldIndex j) l own q) (hData.tables.rectangle (oldIndex j) own)
    (allowedLeft (oldIndex j)) (allowedRight (oldIndex j))
    (minimum (oldIndex j) own) holdAllowed (hData.minimum_le (oldIndex j) own)
  exact directional_minimum_differences_eq_of_attained_full_value
    (fun l q => cost (oldIndex j) l own q)
    (fun l q => otherCost (newIndex j) l (if newIndex j ∈ baseNew then !own else own) q)
    (hData.tables.rectangle (oldIndex j) own)
    (hOtherData.tables.rectangle (newIndex j) (if newIndex j ∈ baseNew then !own else own))
    (otherAllowedLeft (newIndex j)) (otherAllowedRight (newIndex j))
    (minimum (oldIndex j) own)
    (otherMinimum (newIndex j) (if newIndex j ∈ baseNew then !own else own)) reference
    (hOtherData.minimum_allowed (newIndex j) (if newIndex j ∈ baseNew then !own else own))
    (hOtherData.minimum_le (newIndex j) (if newIndex j ∈ baseNew then !own else own))
    (href own) (hvalues own)
    ((htransport own).1 _ holdAllowed.1 holdMin.1)
    ((htransport own).2 _ holdAllowed.2 holdMin.2)

end BurnsideX.Proof
