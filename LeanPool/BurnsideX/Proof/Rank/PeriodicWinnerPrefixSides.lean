/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicWinnerPrefixAnchors

/-! # The final marked side at a fixed early periodic cut

The immediate successor is kept inside the matched prefix. Every later
external face is therefore irrelevant to both the marked body and its root.
The previously checked prefix-only statement is unchanged.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem rank_signed_body_and_root_at_initial_mask
    {m n r N : ℕ} {E : Fin N → Fin N → Prop}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (j k : Fin N) (hNext : j.val + 1 = k.val) (T : Finset (Fin N)) :
    (signedOcc T j).2.1 = (signedOcc (T.filter (fun i => i ≤ k)) j).2.1 ∧
      signedRoots T j = signedRoots (T.filter (fun i => i ≤ k)) j := by
  classical
  have hLocal := finite_subset_locality (fun i : Fin N => i ≤ k) Finset.univ
    (fun S => ((signedOcc S j).2.1, signedRoots S j))
    (by
      intro S _hS i hi hNot
      have hki : k < i := lt_of_not_ge hNot
      have hji : j < i := by change j.val < i.val; change k.val < i.val at hki; omega
      have hNonedge : ¬E i j := by
        intro hEdge
        rcases (hE i j).mp hEdge with hEdge | hEdge
        · exact (not_lt_of_ge hji.le) hEdge.lt
        · have hs := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hEdge)
          change k.val < i.val at hki
          omega
      have hFace := (hSigned.face S i (Finset.mem_sdiff.mp hi).2 j (ne_of_lt hji)).noninteracting
          hNonedge
      exact Prod.ext hFace.1 hFace.2.1)
    T (Finset.subset_univ _)
  exact ⟨congrArg (fun z : List (Fin m × Bool) × FreeGroup (Fin m) => z.1) hLocal,
    congrArg (fun z : List (Fin m × Bool) × FreeGroup (Fin m) => z.2) hLocal⟩

theorem rank_winner_final_side_before_periodic_common_cut_eq (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
    (hOtherSelected : ∀ i : Fin M, i ∈ U ↔ otherChoice i.val = true) :
    ∃ hKM : owner.val + 1 ≤ M, ∀ j k : Fin owner.val,
      (familyOcc ∅ (Fin.castLE (show owner.val + 1 ≤ N by have := owner.isLt; omega)
          j.castSucc)).1.length ≤ P.length →
      j.val + 1 = k.val →
      (familyOcc ∅ (Fin.castLE (show owner.val + 1 ≤ N by have := owner.isLt; omega)
          k.castSucc)).1.length ≤ P.length →
      choice j.val = otherChoice j.val ∧
        (signedOcc T (Fin.castLE (show owner.val + 1 ≤ N by have := owner.isLt; omega)
            j.castSucc)).1 =
          (otherSignedOcc U (Fin.castLE hKM j.castSucc)).1 ∧
        (signedOcc T (Fin.castLE (show owner.val + 1 ≤ N by have := owner.isLt; omega)
            j.castSucc)).2.1 =
          (otherSignedOcc U (Fin.castLE hKM j.castSucc)).2.1 ∧
        signedRoots T (Fin.castLE (show owner.val + 1 ≤ N by have := owner.isLt; omega)
            j.castSucc) =
          otherSignedRoots U (Fin.castLE hKM j.castSucc) := by
  classical
  obtain ⟨hKM, hExisting⟩ := rank_winner_final_prefix_before_periodic_common_cut_eq
    (hm := hm) (hn := hn) (hbound := hbound) (hr := hr) (triangles := triangles) (hprev := hprev)
    (hRun := hRun) (hOtherRun := hOtherRun) (a := a) (ha := ha) (hacyc := hacyc) (hnot := hnot)
    (P := P) (Q := Q) (common := common) (oldTail := oldTail) (newTail := newTail)
    (D := D) (hD := hD) (hPower := hPower) (hA := hA) (hB := hB)
    (owner := owner) (reference := reference) (hOwnerFits := hOwnerFits) (hOwnerLate := hOwnerLate)
    (hReferenceLeft := hReferenceLeft) (hReferenceRight := hReferenceRight)
        (hReferenceShort := hReferenceShort)
    (T := T) (U := U) (hSelected := hSelected) (hOtherSelected := hOtherSelected)
  have hKN : owner.val + 1 ≤ N := by have := owner.isLt; omega
  let f : Fin owner.val → Fin N := fun j => Fin.castLE hKN j.castSucc
  let g : Fin owner.val → Fin M := fun j => Fin.castLE hKM j.castSucc
  have hf : StrictMono f := by intro i j hij; exact hij
  have hg : StrictMono g := by intro i j hij; exact hij
  have hcores : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hcores' : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles := by
    simpa only [Nat.add_sub_cancel] using hcores
  obtain ⟨otherOwner, _ownerTail, hOwnerValue, _hCommon, _hTail, hOtherOwner, hOtherRoot,
      _hOtherLength⟩ :=
    rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound hcores'
      common oldTail newTail hA hB owner hOwnerFits
  have hOtherOwnerCast : otherOwner = Fin.castLE hKM (Fin.last owner.val) := Fin.ext hOwnerValue
  have hOwner :
      (signedOcc ∅ owner).1 = (otherSignedOcc ∅ (Fin.castLE hKM (Fin.last owner.val))).1 ∧
      signedRoots ∅ owner = otherSignedRoots ∅ (Fin.castLE hKM (Fin.last owner.val)) := by
    rw [← hOtherOwnerCast,
      ((hRun.signed.side ∅ owner).unprocessed (Finset.notMem_empty _)).1,
      ((hOtherRun.signed.side ∅ otherOwner).unprocessed (Finset.notMem_empty _)).1,
      ((hRun.signed.side ∅ owner).unprocessed (Finset.notMem_empty _)).2,
      ((hOtherRun.signed.side ∅ otherOwner).unprocessed (Finset.notMem_empty _)).2]
    exact ⟨(congrArg (fun z => z.1) hOtherOwner).symm, hOtherRoot.symm⟩
  have hInitial (k : Fin owner.val) :
      (signedOcc ∅ (f k)).1 = (otherSignedOcc ∅ (g k)).1 ∧
      (signedOcc ∅ (f k)).2.1 = (otherSignedOcc ∅ (g k)).2.1 ∧
      signedRoots ∅ (f k) = otherSignedRoots ∅ (g k) := by
    have hBefore : f k < owner := k.isLt
    have hFits := ((hRun.original_mark (f k)).1.end_lt_of_start_lt A
      (familyOcc ∅ (f k)).1 (familyOcc ∅ (f k)).2.1 (familyOcc ∅ (f k)).2.2
      (familyOcc ∅ owner).1 (familyOcc ∅ owner).2.1 (familyOcc ∅ owner).2.2
      (hRun.original_mark owner).1 (hRun.family.ordered hBefore)).trans hOwnerFits
    obtain ⟨otherK, _tail, hValue, _hCommon, _hTail, hOtherK, hRoot, _hLength⟩ :=
      rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound hcores'
        common oldTail newTail hA hB (f k) hFits
    have hCast : otherK = g k := Fin.ext hValue
    rw [← hCast,
      ((hRun.signed.side ∅ (f k)).unprocessed (Finset.notMem_empty _)).1,
      ((hOtherRun.signed.side ∅ otherK).unprocessed (Finset.notMem_empty _)).1,
      ((hRun.signed.side ∅ (f k)).unprocessed (Finset.notMem_empty _)).2,
      ((hOtherRun.signed.side ∅ otherK).unprocessed (Finset.notMem_empty _)).2]
    exact ⟨(congrArg (fun z => z.1) hOtherK).symm,
      (congrArg (fun z => z.2.1) hOtherK).symm, hRoot.symm⟩
  obtain ⟨_tail, _otherTail, hAtMask⟩ := rank_prepared_signed_earlier_prefix_cubes_at_last_bit
    (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
    (hprev := hcores) (f := f) (g := g) (hf := hf) (hg := hg)
    (j := owner) (otherJ := Fin.castLE hKM (Fin.last owner.val))
    (hBefore := fun j => j.isLt) (hOtherBefore := fun j => j.isLt)
    (hOwner := hOwner) (hInitial := hInitial) (own := false)
  simp only [Bool.false_eq_true, ite_false, Finset.union_empty] at hAtMask
  refine ⟨hKM, ?_⟩
  intro j k hEarly hNext hNextEarly
  let S := Finset.univ.filter (fun q : Fin owner.val => f q ∈ T ∧ q ≤ k)
  have hBits (q : Fin owner.val) (hqk : q ≤ k) : f q ∈ T ↔ g q ∈ U := by
    rw [hSelected, hOtherSelected]
    change choice q.val = true ↔ otherChoice q.val = true
    rw [(hExisting q ((hRun.family.ordered.monotone (hf.monotone hqk)).trans hNextEarly)).1]
  have hOldImage : S.image f = T.filter (fun i => i ≤ f k) := by
    ext i
    constructor
    · intro hi
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2.1,
        hf.monotone (Finset.mem_filter.mp hq).2.2⟩
    · intro hi
      obtain ⟨hiT, hik⟩ := Finset.mem_filter.mp hi
      let q : Fin owner.val := ⟨i.val, by have := k.isLt; change i.val ≤ k.val at hik; omega⟩
      have hqi : f q = i := Fin.ext rfl
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa only [hqi] using And.intro hiT (show q ≤ k from hik)⟩, hqi⟩
  have hNewImage : S.image g = U.filter (fun i => i ≤ g k) := by
    ext i
    constructor
    · intro hi
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
      have hqk := (Finset.mem_filter.mp hq).2.2
      exact Finset.mem_filter.mpr ⟨(hBits q hqk).mp (Finset.mem_filter.mp hq).2.1, hg.monotone hqk⟩
    · intro hi
      obtain ⟨hiU, hik⟩ := Finset.mem_filter.mp hi
      let q : Fin owner.val := ⟨i.val, by have := k.isLt; change i.val ≤ k.val at hik; omega⟩
      have hqi : g q = i := Fin.ext rfl
      have hqk : q ≤ k := hik
      have hqT : f q ∈ T := (hBits q hqk).mpr (by simpa only [hqi] using hiU)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqT, hqk⟩, hqi⟩
  obtain ⟨_commonPrefix, _hOldWord, _hNewWord, _hInside, hMarks⟩ := hAtMask S
  have hOld := rank_signed_body_and_root_at_initial_mask hRun.signed hRun.family.graph
    (f j) (f k) hNext T
  have hNew := rank_signed_body_and_root_at_initial_mask hOtherRun.signed hOtherRun.family.graph
    (g j) (g k) hNext U
  rw [← hOldImage] at hOld
  rw [← hNewImage] at hNew
  exact ⟨(hExisting j hEarly).1, (hExisting j hEarly).2,
    hOld.1.trans ((hMarks j).2.1.trans hNew.1.symm),
    hOld.2.trans ((hMarks j).2.2.trans hNew.2.symm)⟩

end BurnsideX.Proof
