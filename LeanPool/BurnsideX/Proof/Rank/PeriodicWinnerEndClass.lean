/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicWinnerEndActions

/-! # Exact fixed boundary actions in the actual no-interior winner output

The two end masks are the actual selected subsets of the complete source
family. Opposite-side independence combines their separately matched actions.
All constants on the right come from the reference source run alone.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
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
    (choice otherChoice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n r N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n r M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    (hA : A ∈ canonicalWords n (r - 1)) (hB : B ∈ canonicalWords n (r - 1))
    (hMuA : ¬HasLargeRankPower n r ((n : ℚ) - 123) A)
    (hMuB : ¬HasLargeRankPower n r ((n : ℚ) - 123) B)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ q ≤ r, relators n q))
    (P Q : List (Fin m × Bool)) (Npow Mpow : ℕ)
    (hNpow : 15 ≤ Npow) (hMpow : 15 ≤ Mpow)
    (hAword : A.toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (hBword : B.toWord = P ++ (List.replicate Mpow a.toWord).flatten ++ Q)
    (hNoInterior : ∀ i : Fin N, ¬(P.length < (familyOcc ∅ i).1.length ∧
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + Npow * a.toWord.length))
    (hOtherNoInterior : ∀ i : Fin M, ¬(P.length < (otherFamilyOcc ∅ i).1.length ∧
      (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + Mpow *
          a.toWord.length))

include m n hm hn hbound r hr triangles hprev A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hRun
    hOtherRun hA hB hMuA hMuB a ha hnot P Q Npow Mpow hNpow hMpow hAword hBword hNoInterior
    hOtherNoInterior in
theorem rank_no_interior_winner_old_quotient_eq :
    let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ r - 1, relators (m := m) n q))
    f (otherWords (Finset.univ.filter (fun i : Fin M => otherChoice i.val = true))) =
      f (words (Finset.univ.filter (fun i : Fin N => choice i.val = true ∧
        (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + 2 * a.toWord.length))) *
        (f A)⁻¹ * f B * (f A)⁻¹ *
        f (words (Finset.univ.filter (fun i : Fin N => choice i.val = true ∧
          (familyOcc ∅ i).2.2.length + (familyOcc ∅ i).2.1.length < Q.length + 2 *
              a.toWord.length))) := by
  classical
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ r - 1, relators (m := m) n q))
  let LA := Finset.univ.filter (fun i : Fin N => choice i.val = true ∧
    (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + 2 * a.toWord.length)
  let RA := Finset.univ.filter (fun i : Fin N => choice i.val = true ∧
    (familyOcc ∅ i).2.2.length + (familyOcc ∅ i).2.1.length < Q.length + 2 * a.toWord.length)
  let LB := Finset.univ.filter (fun i : Fin M => otherChoice i.val = true ∧
    (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + 2 *
        a.toWord.length)
  let RB := Finset.univ.filter (fun i : Fin M => otherChoice i.val = true ∧
    (otherFamilyOcc ∅ i).2.2.length + (otherFamilyOcc ∅ i).2.1.length < Q.length + 2 *
        a.toWord.length)
  let T := Finset.univ.filter (fun i : Fin M => otherChoice i.val = true)
  change f (otherWords T) = f (words LA) * (f A)⁻¹ * f B * (f A)⁻¹ * f (words RA)
  have hCore : ∀ q, q ≤ r - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q hq).toRankCoreHypotheses
  obtain ⟨K, hKN, hKM, _hLeft, hOtherLeft, _hCube, _hChoices⟩ :=
    exists_rank_no_interior_matching_left_end_cube
      (hm := hm) (hn := hn) (hbound := hbound) (hr := hr) (triangles := triangles) (hprev := hprev)
      (hRun := hRun) (hOtherRun := hOtherRun) (hA := hA) (a := a) (ha := ha) (hnot := hnot)
      (P := P) (Q := Q) (otherQ := Q) (Npow := Npow) (Mpow := Mpow)
      (hNpow := hNpow) (hMpow := hMpow) (hAword := hAword) (hBword := hBword)
      (hNoInterior := hNoInterior) (hOtherNoInterior := hOtherNoInterior)
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hnotOld : a ^ n ∉ (⋃ q ≤ r - 1, relators n q) := by
    rintro hOld
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨hqr, haq⟩ := Set.mem_iUnion.mp hq
    exact hnot (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨by omega, haq⟩⟩)
  have hCan := isCyclicallyCanonical_of_power_occurrence a ha hnotOld
    ⟨A, hA, (flatten_replicate_prefix a.toWord hNpow).isInfix.trans ⟨P, Q, hAword.symm⟩⟩
  have hGroups (i : Fin M) :
      (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + 2 *
          a.toWord.length ∨
        P.length + (Mpow - 2) * a.toWord.length < (otherFamilyOcc ∅ i).1.length := by
    obtain ⟨hMax, hRel, _hPeriod, ⟨Kpow, hFraction⟩, _hLong, _hMeasure⟩ := hOtherRun.original_mark i
    exact rank_fractional_boundary_placement_of_no_strict_interior hm hn hbound hr hCore
      a (otherFamilyRoots ∅ i) B ha hCan hnot hRel P Q
      (otherFamilyOcc ∅ i).1 (otherFamilyOcc ∅ i).2.1 (otherFamilyOcc ∅ i).2.2 Mpow Kpow hMpow
      hBword hMax hFraction (hOtherNoInterior i)
  have hWhole (i : Fin M) :
      (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length + (otherFamilyOcc ∅
          i).2.2.length =
        P.length + Mpow * a.toWord.length + Q.length := by
    have hMark := ((isMaximalRankOccurrence_iff n r B _ _ _).mp (hOtherRun.original_mark i).1).2.1
    simpa only [List.length_append, PowerRemainder.length_flatten_replicate, Nat.add_assoc] using
      congrArg List.length (hMark.symm.trans hBword)
  have hMCopies : (Mpow - 2) * a.toWord.length + 2 * a.toWord.length = Mpow * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ Mpow)]
  have hMLower := Nat.mul_le_mul_right a.toWord.length hMpow
  have hRightComplement (i : Fin M) :
      (otherFamilyOcc ∅ i).2.2.length + (otherFamilyOcc ∅ i).2.1.length < Q.length + 2 *
          a.toWord.length ↔
        ¬((otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + 2 *
            a.toWord.length) := by
    have hTotal := hWhole i
    constructor
    · intro hRight hLeft
      omega
    · intro hNotLeft
      rcases hGroups i with hLeft | hRight
      · exact False.elim (hNotLeft hLeft)
      · omega
  have hPartition : T = LB ∪ RB := by
    ext i
    simp only [T, LB, RB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_cases hLeft : (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length
          + 2 * a.toWord.length
      · exact Or.inl ⟨hi, hLeft⟩
      · exact Or.inr ⟨hi, (hRightComplement i).mpr hLeft⟩
    · rintro (hi | hi) <;> exact hi.1
  have hRightBounds : ∀ i ∈ RB, K ≤ i.val := by
    intro i hi
    have hRight := (Finset.mem_filter.mp hi).2.2
    by_contra hBefore
    exact ((hRightComplement i).mp hRight) ((hOtherLeft i).mpr (by omega))
  let S := Finset.univ.filter (fun i : Fin K => otherChoice i.val = true)
  have hImage : S.image (Fin.castLE hKM) = LB := by
    ext i
    simp only [S, LB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, (hOtherLeft _).mpr j.isLt⟩
    · rintro ⟨hi, hLeft⟩
      exact ⟨⟨i.val, (hOtherLeft i).mp hLeft⟩, hi, Fin.ext rfl⟩
  have hMixed := rank_certification_prefix_left_action_independent_of_right_mask hOtherRun.family
    (hCore (r - 1) le_rfl) hOtherRun.signed (by omega) (by omega) K hKM RB hRightBounds S
  change f (otherWords (S.image (Fin.castLE hKM) ∪ RB)) * (f (otherWords RB))⁻¹ =
    f (otherWords (S.image (Fin.castLE hKM))) * (f B)⁻¹ at hMixed
  rw [hImage, ← hPartition] at hMixed
  have hLeftAction := rank_no_interior_left_winner_action_eq
    (hm := hm) (hn := hn) (hbound := hbound) (hr := hr) (triangles := triangles) (hprev := hprev)
    (hRun := hRun) (hOtherRun := hOtherRun) (hA := hA) (a := a) (ha := ha) (hnot := hnot)
    (P := P) (Q := Q) (otherQ := Q) (Npow := Npow) (Mpow := Mpow)
    (hNpow := hNpow) (hMpow := hMpow) (hAword := hAword) (hBword := hBword)
    (hNoInterior := hNoInterior) (hOtherNoInterior := hOtherNoInterior)
  change f (words LA) * (f A)⁻¹ = f (otherWords LB) * (f B)⁻¹ at hLeftAction
  have hRightAction := rank_no_interior_right_winner_action_eq
    (hm := hm) (hn := hn) (hbound := hbound) (hr := hr) (triangles := triangles) (hprev := hprev)
    (hRun := hRun) (hOtherRun := hOtherRun) (hA := hA) (hB := hB) (hMuA := hMuA) (hMuB := hMuB)
    (a := a) (ha := ha) (hnot := hnot) (P := P) (otherP := P) (Q := Q)
    (Npow := Npow) (Mpow := Mpow) (hNpow := hNpow) (hMpow := hMpow)
    (hAword := hAword) (hBword := hBword) (hNoInterior := hNoInterior)
        (hOtherNoInterior := hOtherNoInterior)
  change (f A)⁻¹ * f (words RA) = (f B)⁻¹ * f (otherWords RB) at hRightAction
  have hFull : f (otherWords T) = (f (words LA) * (f A)⁻¹) * f (otherWords RB) := by
    calc
      _ = (f (otherWords T) * (f (otherWords RB))⁻¹) * f (otherWords RB) := by
        simp only [mul_assoc, inv_mul_cancel, mul_one]
      _ = _ := by rw [hMixed, ← hLeftAction]
  have hRightValue : f (otherWords RB) = f B * ((f A)⁻¹ * f (words RA)) := by
    calc
      _ = f B * ((f B)⁻¹ * f (otherWords RB)) := by simp only [mul_inv_cancel_left]
      _ = _ := by rw [← hRightAction]
  rw [hFull, hRightValue]
  simp only [mul_assoc]

end

end BurnsideX.Proof
