/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CommonDirectionalMinimumDifferences
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedCapNeighbourBits

/-! # Actual left-cap displacements of compared minimizing corners -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Read directional minimum differences as actual cap displacements.
The baseline in the other cube is the actual supplied base mask, with only
its own bit adjusted. Period lengths are the common positive actual lengths. -/
theorem rank_winner_common_minimum_left_cap_displacements (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
      (signedLeft (if own then insert (oldIndex j) (corners (oldIndex j) own)
        else corners (oldIndex j) own) (oldIndex j)).length +
      (otherSignedLeft
        (if (if newIndex j ∈ baseNew then !own else own)
          then insert (newIndex j) (baseNew.erase (newIndex j)) else baseNew.erase (newIndex j))
        (newIndex j)).length =
      (otherSignedLeft
        (if (if newIndex j ∈ baseNew then !own else own)
          then insert (newIndex j)
            (otherCorners (newIndex j) (if newIndex j ∈ baseNew then !own else own))
          else otherCorners (newIndex j) (if newIndex j ∈ baseNew then !own else own))
        (newIndex j)).length +
      (signedLeft (if own then insert (oldIndex j) ∅ else ∅) (oldIndex j)).length := by
  classical
  have hcost := rank_winner_common_directional_minimum_differences
    m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M
    (hData := hData) (hOtherData := hOtherData) (hComparison := hComparison)
    (j := j) (reference := reference) hreferenceLeft hreferenceRight
  have hE {P : ℕ} (i k : Fin P) :
      (i.val + 1 = k.val ∨ k.val + 1 = i.val) ↔ i ⋖ k ∨ k ⋖ i := by
    simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  have hmaskSpec {P : ℕ} (k : Fin P) (p : Bool × Bool) (mask : Finset (Fin P))
      (hmask : ∀ i, i ∈ mask ↔ (i ⋖ k ∧ p.1 = true) ∨ (k ⋖ i ∧ p.2 = true)) :
      mask ⊆ Finset.univ.erase k ∧
        (∀ i, i ⋖ k → (i ∈ mask ↔ p.1 = true)) ∧
        (∀ i, k ⋖ i → (i ∈ mask ↔ p.2 = true)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ k := by
        rcases (hmask i).mp hi with h | h
        · exact ne_of_lt h.1.lt
        · exact ne_of_gt h.1.lt
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
    · intro i hi
      rw [hmask]
      constructor
      · rintro (h | h)
        · exact h.2
        · exact False.elim (lt_asymm hi.lt h.1.lt)
      · exact fun h => Or.inl ⟨hi, h⟩
    · intro i hi
      rw [hmask]
      constructor
      · rintro (h | h)
        · exact False.elim (lt_asymm hi.lt h.1.lt)
        · exact h.2
      · exact fun h => Or.inr ⟨hi, h⟩
  have hRefSubset : baseNew.erase (newIndex j) ⊆ Finset.univ.erase (newIndex j) := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩
  have hRefL (i : Fin M) (hi : i ⋖ newIndex j) :
      i ∈ baseNew.erase (newIndex j) ↔ reference.1 = true := by
    have hne : i ≠ newIndex j := ne_of_lt hi.lt
    rw [Finset.mem_erase]
    exact ⟨fun h => (hreferenceLeft i hi).mp h.2,
      fun h => ⟨hne, (hreferenceLeft i hi).mpr h⟩⟩
  have hRefR (i : Fin M) (hi : newIndex j ⋖ i) :
      i ∈ baseNew.erase (newIndex j) ↔ reference.2 = true := by
    have hne : i ≠ newIndex j := ne_of_gt hi.lt
    rw [Finset.mem_erase]
    exact ⟨fun h => (hreferenceRight i hi).mp h.2,
      fun h => ⟨hne, (hreferenceRight i hi).mpr h⟩⟩
  intro own
  let own' := if newIndex j ∈ baseNew then !own else own
  obtain ⟨hOldSubset, hOldL, _hOldR⟩ := hmaskSpec (oldIndex j)
    (minimum (oldIndex j) own) (corners (oldIndex j) own) (hData.corner (oldIndex j) own)
  obtain ⟨hNewSubset, hNewL, _hNewR⟩ := hmaskSpec (newIndex j)
    (otherMinimum (newIndex j) own') (otherCorners (newIndex j) own')
    (hOtherData.corner (newIndex j) own')
  have hold := rank_signed_left_cap_cost_difference hData.signed hE hData.tables own
    (oldIndex j) (corners (oldIndex j) own) ∅ hOldSubset (Finset.empty_subset _)
    (minimum (oldIndex j) own).1 false false hOldL
    (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
    (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
  have hnew := rank_signed_left_cap_cost_difference hOtherData.signed hE hOtherData.tables own'
    (newIndex j) (otherCorners (newIndex j) own') (baseNew.erase (newIndex j))
    hNewSubset hRefSubset (otherMinimum (newIndex j) own').1 reference.1 reference.2
    hNewL hRefL hRefR
  have hratio := hold.trans ((hcost own).1.symm.trans hnew.symm)
  rw [← hComparison.periods j] at hratio
  have hden : (lengths (oldIndex j) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (hData.tables.period_pos (oldIndex j)))
  have hnum := (div_left_inj₀ hden).mp hratio
  have hsum :
      ((signedLeft (if own then insert (oldIndex j) (corners (oldIndex j) own)
        else corners (oldIndex j) own) (oldIndex j)).length : ℚ) +
      (otherSignedLeft (if own' then insert (newIndex j) (baseNew.erase (newIndex j))
        else baseNew.erase (newIndex j)) (newIndex j)).length =
      ((otherSignedLeft (if own' then insert (newIndex j) (otherCorners (newIndex j) own')
        else otherCorners (newIndex j) own') (newIndex j)).length : ℚ) +
      (signedLeft (if own then insert (oldIndex j) ∅ else ∅) (oldIndex j)).length := by
    linarith only [hnum]
  exact_mod_cast hsum

end BurnsideX.Proof
