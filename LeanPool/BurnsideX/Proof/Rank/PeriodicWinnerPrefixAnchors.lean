/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedPrefixDecisionEscape

/-! # Fixed early winner choices at an actual periodic common prefix

Complete literal prefix matching gives the same numeric labels. A differing
early decision would force an actual escaping scan beyond the common owner,
contradicting the checked periodic stopping cut in the designated source.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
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
    (hRun : RankWinnerRunHypotheses m n (r + 1) N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n (r + 1) M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (P Q common oldTail newTail : List (Fin m × Bool)) (D : ℕ) (hD : 6 ≤ D)
    (hPower : A.toWord = P ++ (List.replicate D a.toWord).flatten ++ Q)
    (hA : A.toWord = common ++ oldTail) (hB : B.toWord = common ++ newTail)
    (owner reference : Fin N)
    (hOwnerFits : (familyOcc ∅ owner).1.length + (familyOcc ∅ owner).2.1.length < common.length)
    (hOwnerLate : P.length + 4 * a.toWord.length < (familyOcc ∅ owner).1.length)
    (hReferenceLeft : P.length < (familyOcc ∅ reference).1.length)
    (hReferenceRight : (familyOcc ∅ reference).1.length + (familyOcc ∅ reference).2.1.length <
      P.length + D * a.toWord.length)
    (hReferenceShort : (familyOcc ∅ reference).2.1.length < 2 * a.toWord.length)
    (T : Finset (Fin N)) (U : Finset (Fin M))
    (hSelected : ∀ i : Fin N, i ∈ T ↔ choice i.val = true)
    (hOtherSelected : ∀ i : Fin M, i ∈ U ↔ otherChoice i.val = true)

include m n hm hn hbound r hr triangles hprev A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hRun
    hOtherRun a ha hacyc hnot P Q common oldTail newTail D hD hPower hA hB owner reference
    hOwnerFits hOwnerLate hReferenceLeft hReferenceRight hReferenceShort T U hSelected
    hOtherSelected in
theorem rank_winner_final_prefix_before_periodic_common_cut_eq :
    ∃ hKM : owner.val + 1 ≤ M, ∀ j : Fin owner.val,
      (familyOcc ∅ (Fin.castLE (show owner.val + 1 ≤ N by have := owner.isLt; omega)
          j.castSucc)).1.length ≤
        P.length → choice j.val = otherChoice j.val ∧
          (signedOcc T (Fin.castLE (show owner.val + 1 ≤ N by have := owner.isLt; omega)
              j.castSucc)).1 =
            (otherSignedOcc U (Fin.castLE hKM j.castSucc)).1 := by
  classical
  have hcores : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hcores' : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles := by
    simpa only [Nat.add_sub_cancel] using hcores
  have hKN : owner.val + 1 ≤ N := by have := owner.isLt; omega
  obtain ⟨otherOwner, _ownerTail, hOwnerValue, _hCommon, _hTail, hOtherOwner, hOtherRoot,
      _hOtherLength⟩ :=
    rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound hcores'
      common oldTail newTail hA hB owner hOwnerFits
  have hKM : owner.val + 1 ≤ M := by have := otherOwner.isLt; omega
  have hOwnerCast : Fin.castLE hKN (Fin.last owner.val) = owner := Fin.ext rfl
  have hOtherOwnerCast : otherOwner = Fin.castLE hKM (Fin.last owner.val) := Fin.ext hOwnerValue
  have hOwner :
      (signedOcc ∅ (Fin.castLE hKN (Fin.last owner.val))).1 =
        (otherSignedOcc ∅ (Fin.castLE hKM (Fin.last owner.val))).1 ∧
      signedRoots ∅ (Fin.castLE hKN (Fin.last owner.val)) =
        otherSignedRoots ∅ (Fin.castLE hKM (Fin.last owner.val)) := by
    rw [hOwnerCast, ← hOtherOwnerCast,
      ((hRun.signed.side ∅ owner).unprocessed (Finset.notMem_empty _)).1,
      ((hOtherRun.signed.side ∅ otherOwner).unprocessed (Finset.notMem_empty _)).1,
      ((hRun.signed.side ∅ owner).unprocessed (Finset.notMem_empty _)).2,
      ((hOtherRun.signed.side ∅ otherOwner).unprocessed (Finset.notMem_empty _)).2]
    exact ⟨(congrArg (fun t => t.1) hOtherOwner).symm, hOtherRoot.symm⟩
  have hInitial (j : Fin owner.val) :
      (signedOcc ∅ (Fin.castLE hKN j.castSucc)).1 =
        (otherSignedOcc ∅ (Fin.castLE hKM j.castSucc)).1 ∧
      (signedOcc ∅ (Fin.castLE hKN j.castSucc)).2.1 =
        (otherSignedOcc ∅ (Fin.castLE hKM j.castSucc)).2.1 ∧
      signedRoots ∅ (Fin.castLE hKN j.castSucc) =
        otherSignedRoots ∅ (Fin.castLE hKM j.castSucc) := by
    let i := Fin.castLE hKN j.castSucc
    have hBefore : i < owner := j.isLt
    have hInside : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < common.length := by
      exact ((hRun.original_mark i).1.end_lt_of_start_lt A
        (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
        (familyOcc ∅ owner).1 (familyOcc ∅ owner).2.1 (familyOcc ∅ owner).2.2
        (hRun.original_mark owner).1 (hRun.family.ordered hBefore)).trans hOwnerFits
    obtain ⟨otherI, _tail, hValue, _hCommon, _hTail, hOtherI, hOtherIRoot, _hOtherILength⟩ :=
      rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound hcores'
        common oldTail newTail hA hB i hInside
    have hOtherCast : otherI = Fin.castLE hKM j.castSucc := Fin.ext hValue
    change (signedOcc ∅ i).1 = (otherSignedOcc ∅ (Fin.castLE hKM j.castSucc)).1 ∧
      (signedOcc ∅ i).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM j.castSucc)).2.1 ∧
      signedRoots ∅ i = otherSignedRoots ∅ (Fin.castLE hKM j.castSucc)
    rw [← hOtherCast,
      ((hRun.signed.side ∅ i).unprocessed (Finset.notMem_empty _)).1,
      ((hOtherRun.signed.side ∅ otherI).unprocessed (Finset.notMem_empty _)).1,
      ((hRun.signed.side ∅ i).unprocessed (Finset.notMem_empty _)).2,
      ((hOtherRun.signed.side ∅ otherI).unprocessed (Finset.notMem_empty _)).2]
    exact ⟨(congrArg (fun t => t.1) hOtherI).symm,
      (congrArg (fun t => t.2.1) hOtherI).symm, hOtherIRoot.symm⟩
  have hChoices (j : Fin owner.val)
      (hEarly : (familyOcc ∅ (Fin.castLE hKN j.castSucc)).1.length ≤ P.length) :
      choice j.val = otherChoice j.val := by
    by_contra hDistinct
    obtain ⟨own, hStart, t, g, mask, W, hScan, _hEssential, hReaches, _hInterior⟩ :=
      exists_rank_prepared_source_scan_escape_of_initial_matching
        (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
        (hr := hr) (hprev := hprev) (hKN := hKN) (hKM := hKM) (hOwner := hOwner)
        (hInitial := hInitial) (j := j) (hDistinct := hDistinct)
    have hOrigin : (familyOcc ∅ ⟨j.val, by have := hScan.end_bound; omega⟩).1.length ≤
        P.length := by
      exact hEarly
    obtain ⟨far, _hFarBody, _hFarRoot, _hFarLength, hFarStart, hStop⟩ :=
      exists_periodic_original_label_beyond_scan_stopping_cut hm hn hbound (by omega) hcores'
        hRun.family hRun.original_upper hRun.signed hRun.tables hScan a ha hacyc hnot P Q D hD
            hPower
        reference hReferenceLeft hReferenceRight hReferenceShort hOrigin
    have hFarOwner : far < owner := hRun.family.ordered.lt_iff_lt.mp (lt_of_le_of_lt hFarStart
        hOwnerLate)
    have hFarValue : far.val < owner.val := hFarOwner
    have hStopValue : j.val + t ≤ far.val := hStop
    omega
  let f : Fin owner.val → Fin N := fun j => Fin.castLE hKN j.castSucc
  let g : Fin owner.val → Fin M := fun j => Fin.castLE hKM j.castSucc
  have hf : StrictMono f := by intro i j hij; exact hij
  have hg : StrictMono g := by intro i j hij; exact hij
  obtain ⟨_tail, _otherTail, hAtMask⟩ := rank_prepared_signed_earlier_prefix_cubes_at_last_bit
    (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
    (hprev := hcores) (f := f) (g := g) (hf := hf) (hg := hg)
    (j := Fin.castLE hKN (Fin.last owner.val)) (otherJ := Fin.castLE hKM (Fin.last owner.val))
    (hBefore := fun j => j.isLt) (hOtherBefore := fun j => j.isLt)
    (hOwner := hOwner) (hInitial := hInitial) (own := false)
  simp only [Bool.false_eq_true, ite_false, Finset.union_empty] at hAtMask
  have hOldPrefixLocal (j : Fin N) : (signedOcc T j).1 =
      (signedOcc (T.filter (fun i => i ≤ j)) j).1 := by
    exact finite_subset_locality (fun i : Fin N => i ≤ j) Finset.univ
      (fun S => (signedOcc S j).1)
      (by
        intro S _hS i hi hNot
        have hji : j < i := lt_of_not_ge hNot
        exact ((hRun.signed.face S i (Finset.mem_sdiff.mp hi).2 j (ne_of_lt hji)).before_context
            hji).1)
      T (Finset.subset_univ _)
  have hNewPrefixLocal (j : Fin M) : (otherSignedOcc U j).1 =
      (otherSignedOcc (U.filter (fun i => i ≤ j)) j).1 := by
    exact finite_subset_locality (fun i : Fin M => i ≤ j) Finset.univ
      (fun S => (otherSignedOcc S j).1)
      (by
        intro S _hS i hi hNot
        have hji : j < i := lt_of_not_ge hNot
        exact ((hOtherRun.signed.face S i (Finset.mem_sdiff.mp hi).2 j (ne_of_lt
            hji)).before_context hji).1)
      U (Finset.subset_univ _)
  refine ⟨hKM, ?_⟩
  intro j hEarly
  refine ⟨hChoices j hEarly, ?_⟩
  let S := Finset.univ.filter (fun k : Fin owner.val => f k ∈ T ∧ k ≤ j)
  have hEarlierChoices (k : Fin owner.val) (hkj : k ≤ j) :
      f k ∈ T ↔ g k ∈ U := by
    have hStartLe := hRun.family.ordered.monotone (hf.monotone hkj)
    have hEarlyK : (familyOcc ∅ (f k)).1.length ≤ P.length := hStartLe.trans hEarly
    rw [hSelected, hOtherSelected]
    change choice k.val = true ↔ otherChoice k.val = true
    rw [hChoices k hEarlyK]
  have hOldImage : S.image f = T.filter (fun i => i ≤ f j) := by
    ext i
    constructor
    · intro hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2.1,
        hf.monotone (Finset.mem_filter.mp hk).2.2⟩
    · intro hi
      obtain ⟨hiT, hij⟩ := Finset.mem_filter.mp hi
      let k : Fin owner.val := ⟨i.val, by have := j.isLt; change i.val ≤ j.val at hij; omega⟩
      have hki : f k = i := Fin.ext rfl
      have hkj : k ≤ j := hij
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa only [hki] using And.intro hiT hkj⟩, hki⟩
  have hNewImage : S.image g = U.filter (fun i => i ≤ g j) := by
    ext i
    constructor
    · intro hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      have hkj := (Finset.mem_filter.mp hk).2.2
      exact Finset.mem_filter.mpr ⟨(hEarlierChoices k hkj).mp (Finset.mem_filter.mp hk).2.1,
        hg.monotone hkj⟩
    · intro hi
      obtain ⟨hiU, hij⟩ := Finset.mem_filter.mp hi
      let k : Fin owner.val := ⟨i.val, by have := j.isLt; change i.val ≤ j.val at hij; omega⟩
      have hki : g k = i := Fin.ext rfl
      have hkj : k ≤ j := hij
      have hkT : f k ∈ T := (hEarlierChoices k hkj).mpr (by simpa only [hki] using hiU)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkT, hkj⟩, hki⟩
  obtain ⟨_commonPrefix, _hOldWord, _hNewWord, _hInside, hMarks⟩ := hAtMask S
  rw [hOldPrefixLocal, hNewPrefixLocal, ← hOldImage, ← hNewImage]
  exact (hMarks j).1

end

end BurnsideX.Proof
