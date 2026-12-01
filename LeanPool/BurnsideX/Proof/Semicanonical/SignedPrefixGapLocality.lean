/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationToggleTransport
public import LeanPool.BurnsideX.ART.Turns.FiniteLocality

/-! # The actual word between signed occurrence starts is local

The interval is read from the later actual prefix by dropping the earlier
prefix length. Far-left faces preserve both bodies and suffixes; right faces
preserve both prefixes. Thus no length-only occurrence identification is used.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (h : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include h in
/-- A face outside the actual start-to-start interval fixes its literal gap.
Only the immediate left neighbour can change the earlier starting boundary. -/
theorem rank_signed_prefix_gap_eq_of_external_face
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (j k : Fin N) (hjk : j ≤ k) (T : Finset (Fin N)) (i : Fin N) (hi : i ∉ T)
    (hOutside : i.val + 1 < j.val ∨ k < i) :
    (signedOcc (insert i T) k).1.drop (signedOcc (insert i T) j).1.length =
      (signedOcc T k).1.drop (signedOcc T j).1.length := by
  rcases eq_or_lt_of_le hjk with rfl | hjk
  · simp only [List.drop_length]
  rcases hOutside with hleft | hright
  · have hij : i < j := by change i.val < j.val; omega
    have hik : i < k := hij.trans hjk
    have hneJ : j ≠ i := ne_of_gt hij
    have hneK : k ≠ i := ne_of_gt hik
    have hNonedge (q : Fin N) (hjq : j ≤ q) : ¬E i q := by
      intro hEdge
      rcases (hE i q).mp hEdge with hEdge | hEdge
      · have hs := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hEdge)
        change j.val ≤ q.val at hjq
        omega
      · exact (not_lt_of_ge (hij.le.trans hjq)) hEdge.lt
    have hFaceJ := h.face T i hi j hneJ
    have hFaceK := h.face T i hi k hneK
    have hBodyJ := (hFaceJ.noninteracting (hNonedge j le_rfl)).1
    have hBodyK := (hFaceK.noninteracting (hNonedge k hjk.le)).1
    have hTailJ := (hFaceJ.after_context hij).1
    have hTailK := (hFaceK.after_context hik).1
    have hWord (U : Finset (Fin N)) (q : Fin N) :
        (words U).toWord = (signedOcc U q).1 ++ (signedOcc U q).2.1 ++ (signedOcc U q).2.2 :=
      ((isMaximalRankOccurrence_iff n r (words U) _ _ _).mp (h.side U q).maximal).2.1
    have hGap (U : Finset (Fin N)) : ∃ gap : List (Fin m × Bool),
        (signedOcc U k).1 = (signedOcc U j).1 ++ gap ∧
        gap ++ (signedOcc U k).2.1 ++ (signedOcc U k).2.2 =
          (signedOcc U j).2.1 ++ (signedOcc U j).2.2 := by
      obtain ⟨gap, hgap⟩ := List.prefix_of_prefix_length_le
        (show (signedOcc U j).1 <+: (words U).toWord from
          ⟨(signedOcc U j).2.1 ++ (signedOcc U j).2.2,
            by simpa only [List.append_assoc] using (hWord U j).symm⟩)
        (show (signedOcc U k).1 <+: (words U).toWord from
          ⟨(signedOcc U k).2.1 ++ (signedOcc U k).2.2,
            by simpa only [List.append_assoc] using (hWord U k).symm⟩)
        (h.ordered U hjk).le
      refine ⟨gap, hgap.symm, ?_⟩
      apply List.append_cancel_left (as := (signedOcc U j).1)
      simpa only [← hgap, List.append_assoc] using (hWord U k).symm.trans (hWord U j)
    obtain ⟨oldGap, hOldPrefix, hOldTail⟩ := hGap T
    obtain ⟨newGap, hNewPrefix, hNewTail⟩ := hGap (insert i T)
    rw [hBodyJ, hBodyK, hTailJ, hTailK] at hNewTail
    have hGapEq : newGap = oldGap := by
      apply List.append_cancel_right (bs := (signedOcc T k).2.1 ++ (signedOcc T k).2.2)
      simpa only [List.append_assoc] using hNewTail.trans hOldTail.symm
    simp only [hNewPrefix, hOldPrefix, List.drop_left, hGapEq]
  · have hji : j < i := hjk.trans hright
    have hFaceJ := h.face T i hi j (ne_of_lt hji)
    have hFaceK := h.face T i hi k (ne_of_lt hright)
    simp only [(hFaceJ.before_context hji).1, (hFaceK.before_context hright).1]

include h in
/-- The final actual gap depends only on the selected labels from the
left immediate neighbour through the later mark. It includes the exact gap
word and therefore its actual start displacement. -/
theorem rank_signed_prefix_gap_eq_interval_mask
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (j k : Fin N) (hjk : j ≤ k) (T : Finset (Fin N)) :
    (signedOcc T k).1.drop (signedOcc T j).1.length =
      (signedOcc (T.filter (fun i => j.val ≤ i.val + 1 ∧ i ≤ k)) k).1.drop
        (signedOcc (T.filter (fun i => j.val ≤ i.val + 1 ∧ i ≤ k)) j).1.length := by
  classical
  exact finite_subset_locality (fun i : Fin N => j.val ≤ i.val + 1 ∧ i ≤ k) Finset.univ
    (fun U => (signedOcc U k).1.drop (signedOcc U j).1.length)
    (by
      intro U _hU i hi hNot
      apply rank_signed_prefix_gap_eq_of_external_face h hE j k hjk U i (Finset.mem_sdiff.mp hi).2
      by_cases hLeft : i.val + 1 < j.val
      · exact Or.inl hLeft
      · exact Or.inr (lt_of_not_ge (fun hik => hNot ⟨by omega, hik⟩)))
    T (Finset.subset_univ T)

include h in
/-- Matching every selected bit in the relevant actual interval identifies
its literal prefix gap, regardless of all external selected labels. -/
theorem rank_signed_prefix_gap_eq_of_matching_interval_mask
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (j k : Fin N) (hjk : j ≤ k) (S T : Finset (Fin N))
    (hBits : ∀ i : Fin N, j.val ≤ i.val + 1 ∧ i ≤ k → (i ∈ S ↔ i ∈ T)) :
    (signedOcc S k).1.drop (signedOcc S j).1.length =
      (signedOcc T k).1.drop (signedOcc T j).1.length := by
  classical
  have hFilter : S.filter (fun i => j.val ≤ i.val + 1 ∧ i ≤ k) =
      T.filter (fun i => j.val ≤ i.val + 1 ∧ i ≤ k) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · exact fun hi => ⟨(hBits i hi.2).mp hi.1, hi.2⟩
    · exact fun hi => ⟨(hBits i hi.2).mpr hi.1, hi.2⟩
  rw [rank_signed_prefix_gap_eq_interval_mask h hE j k hjk S,
    rank_signed_prefix_gap_eq_interval_mask h hE j k hjk T, hFilter]

end

/-- A matched local cube and matching selected local bits transport the
FINAL actual start-to-start word and its exact displacement. No equality of
absolute prefixes in the two ambient outputs is assumed. -/
theorem rank_signed_final_prefix_gap_eq_of_matching_window_interval
    {m n r N M K : ℕ} {E : Fin N → Fin N → Prop} {F : Fin M → Fin M → Prop}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    (h : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hOther : RankCertificationSignedFamilyHypotheses m n r M F otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots otherSignedLeft
          otherSignedRight
      otherSideCores otherSideCoreRoots)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (hF : ∀ i j, F i j ↔ i ⋖ j ∨ j ⋖ i)
    (f : Fin K → Fin N) (g : Fin K → Fin M) (oldBase newBase : ℕ)
    (hPosition : ∀ i, (f i).val = oldBase + i.val)
    (hOtherPosition : ∀ i, (g i).val = newBase + i.val)
    (H H' : List (Fin m × Bool))
    (hCube : ∀ S : Finset (Fin K), ∀ i, ∃ P : List (Fin m × Bool),
      (signedOcc (S.image f) (f i)).1 = H ++ P ∧
      (otherSignedOcc (S.image g) (g i)).1 = H' ++ P)
    (T : Finset (Fin N)) (U : Finset (Fin M))
    (j k : Fin K) (hjk : j ≤ k) (hPrevious : 0 < j.val)
    (hSelected : ∀ i, j.val ≤ i.val + 1 ∧ i ≤ k → (f i ∈ T ↔ g i ∈ U)) :
    (signedOcc T (f k)).1.drop (signedOcc T (f j)).1.length =
      (otherSignedOcc U (g k)).1.drop (otherSignedOcc U (g j)).1.length ∧
      (signedOcc T (f k)).1.length + (otherSignedOcc U (g j)).1.length =
        (otherSignedOcc U (g k)).1.length + (signedOcc T (f j)).1.length := by
  classical
  let S := Finset.univ.filter (fun i : Fin K => f i ∈ T)
  have hCovered {J : ℕ} (map : Fin K → Fin J) (base : ℕ)
      (hMap : ∀ i, (map i).val = base + i.val) (i : Fin J)
      (hi : (map j).val ≤ i.val + 1 ∧ i ≤ map k) : ∃ q, map q = i := by
    have hJ := hMap j
    have hK := hMap k
    have hiK : i.val ≤ (map k).val := hi.2
    have hBase : base ≤ i.val := by omega
    let q : Fin K := ⟨i.val - base, by have := k.isLt; omega⟩
    exact ⟨q, Fin.ext (by rw [hMap q]; change base + (i.val - base) = i.val; omega)⟩
  have hOrder : f j ≤ f k := by
    change (f j).val ≤ (f k).val
    rw [hPosition, hPosition]
    exact Nat.add_le_add_left hjk _
  have hOtherOrder : g j ≤ g k := by
    change (g j).val ≤ (g k).val
    rw [hOtherPosition, hOtherPosition]
    exact Nat.add_le_add_left hjk _
  have hOldGap := rank_signed_prefix_gap_eq_of_matching_interval_mask h hE (f j) (f k) hOrder
    T (S.image f) (by
      intro i hi
      obtain ⟨q, rfl⟩ := hCovered f oldBase hPosition i hi
      constructor
      · intro hq
        exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
      · intro hq
        obtain ⟨q', hq', hEq⟩ := Finset.mem_image.mp hq
        exact hEq ▸ (Finset.mem_filter.mp hq').2)
  have hNewGap := rank_signed_prefix_gap_eq_of_matching_interval_mask hOther hF (g j)
      (g k) hOtherOrder
    U (S.image g) (by
      intro i hi
      obtain ⟨q, rfl⟩ := hCovered g newBase hOtherPosition i hi
      have hRelevant : j.val ≤ q.val + 1 ∧ q ≤ k := by
        have hJ := hOtherPosition j
        have hK := hOtherPosition k
        have hQ := hOtherPosition q
        have hiK : (g q).val ≤ (g k).val := hi.2
        constructor
        · omega
        · change q.val ≤ k.val
          omega
      constructor
      · intro hq
        exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hSelected q hRelevant).mpr hq⟩, rfl⟩
      · intro hq
        obtain ⟨q', hq', hEq⟩ := Finset.mem_image.mp hq
        have hRelevant' : j.val ≤ q'.val + 1 ∧ q' ≤ k := by
          have hEqVal := congrArg Fin.val hEq
          have hQ' := hOtherPosition q'
          have hQ := hOtherPosition q
          have hQK : q.val ≤ k.val := hRelevant.2
          constructor
          · omega
          · change q'.val ≤ k.val
            omega
        exact hEq ▸ (hSelected q' hRelevant').mp (Finset.mem_filter.mp hq').2)
  obtain ⟨Pj, hOldJ, hNewJ⟩ := hCube S j
  obtain ⟨Pk, hOldK, hNewK⟩ := hCube S k
  have hLocalGap : (signedOcc (S.image f) (f k)).1.drop
      (signedOcc (S.image f) (f j)).1.length =
      (otherSignedOcc (S.image g) (g k)).1.drop
        (otherSignedOcc (S.image g) (g j)).1.length := by
    simp only [hOldJ, hOldK, hNewJ, hNewK, List.length_append, List.drop_length_add_append]
  have hGap := hOldGap.trans (hLocalGap.trans hNewGap.symm)
  refine ⟨hGap, ?_⟩
  have hLength := congrArg List.length hGap
  simp only [List.length_drop] at hLength
  have hOldOrder := (h.ordered T).monotone hOrder
  have hNewOrder := (hOther.ordered U).monotone hOtherOrder
  omega

end BurnsideX.Proof
