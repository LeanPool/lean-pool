/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSeparatedGuardProfiles
public import LeanPool.BurnsideX.Proof.Turns.TwoGuardComplementTail
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationOriginalWindowLabels
public import LeanPool.BurnsideX.ART.Word.SeparatedMarkerCopies

/-! # Two actual current guards give the full positioned prefix cubes -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The largest varying label is turned last with its original right tail.
The same supplied complement stays strictly before the second guard ends.
Earlier endpoints are ordered below it; later labels keep their right tail.
Thus no eligible sentinel or foreign-period span is required. -/
theorem rank_certification_guard_and_bounds_at_every_mask_of_two_markers_from_base
    {m n r N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (base selected : Finset (Fin N)) (hDisjoint : Disjoint selected base) (a c : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r) (basePrefix tail : List (Fin m × Bool))
    (hBase : (words base).toWord = basePrefix ++ (List.replicate 15 c.toWord).flatten ++ tail)
    (hMarkers : ∀ i ∈ selected, ∃ P between : List (Fin m × Bool),
      (familyOcc base i).2.2 = P ++ (List.replicate 15 a.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail) :
    ∀ S : Finset (Fin N), S ⊆ selected → ∃ outputHead : List (Fin m × Bool),
      (words (base ∪ S)).toWord = outputHead ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
      ∀ j ∈ selected, (signedOcc (base ∪ S) j).1.length +
        (signedOcc (base ∪ S) j).2.1.length <
          (outputHead ++ (List.replicate 15 c.toWord).flatten).length := by
  classical
  intro S hS
  obtain ⟨outputHead, hWord⟩ :=
    rank_certification_suffix_guard_at_every_mask_of_markers_from_base
      hm hn hbound hr hprev hFamily hSigned base selected hDisjoint a c ha
      basePrefix tail hBase hMarkers S hS
  have hFirstPos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun he =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp he))
  have hContext (j : Fin N) (hLeft : ∀ q ∈ S, q < j) :
      (signedOcc (base ∪ S) j).2.2 = (signedOcc base j).2.2 := by
    let value := fun U : Finset (Fin N) => (signedOcc U j).2.2
    let ambient := base ∪ S
    have hFace (U : Finset (Fin N)) (_hU : U ⊆ ambient) (q : Fin N)
        (hq : q ∈ ambient \ U) (hRemove : ¬(¬q < j)) :
        value (insert q U) = value U := by
      have hqj : q < j := by simpa only [not_not] using hRemove
      exact ((hSigned.face U q (Finset.mem_sdiff.mp hq).2 j (ne_of_gt hqj)).after_context hqj).1
    have hFilter : ambient.filter (fun q => ¬q < j) = base.filter (fun q => ¬q < j) := by
      ext q
      simp only [ambient, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hq | hq, hKeep⟩
        · exact ⟨hq, hKeep⟩
        · exact False.elim (hKeep (hLeft q hq))
      · rintro ⟨hq, hKeep⟩
        exact ⟨Or.inl hq, hKeep⟩
    exact (finite_subset_locality (fun q : Fin N => ¬q < j) ambient value hFace
      ambient (Finset.Subset.refl _)).trans ((congrArg value hFilter).trans
        (finite_subset_locality (fun q : Fin N => ¬q < j) ambient value hFace base
          Finset.subset_union_left).symm)
  have hLater (j : Fin N) (hj : j ∈ selected) (hLeft : ∀ q ∈ S, q < j) :
      (signedOcc (base ∪ S) j).1.length + (signedOcc (base ∪ S) j).2.1.length <
        (outputHead ++ (List.replicate 15 c.toWord).flatten).length := by
    have hjBase : j ∉ base := fun h => (Finset.disjoint_left.mp hDisjoint) hj h
    have hOriginal := ((hSigned.side base j).unprocessed hjBase).1
    obtain ⟨P, between, hTail⟩ := hMarkers j hj
    have hw := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp
      (hSigned.side (base ∪ S) j).maximal).2.1
    rw [hContext j hLeft, hOriginal, hTail] at hw
    have hLen := congrArg List.length (hw.symm.trans hWord)
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLen ⊢
    omega
  refine ⟨outputHead, hWord, ?_⟩
  by_cases hEmpty : S = ∅
  · intro j hj
    exact hLater j hj (by simp only [hEmpty, Finset.notMem_empty, false_implies, implies_true])
  have hNonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  let i := S.max' hNonempty
  let V := S.erase i
  let T := base ∪ V
  have hi : i ∈ S := Finset.max'_mem S hNonempty
  have hiBase : i ∉ base := fun h => (Finset.disjoint_left.mp hDisjoint) (hS hi) h
  have hiT : i ∉ T := by
    simp only [T, Finset.mem_union, not_or]
    exact ⟨hiBase, Finset.notMem_erase i S⟩
  have hInsert : insert i T = base ∪ S := by
    dsimp only [T, V]
    rw [← Finset.union_insert, Finset.insert_erase hi]
  have hErase : (base ∪ S).erase i = T := by
    rw [← hInsert, Finset.erase_insert hiT]
  have hLeft (q : Fin N) (hq : q ∈ V) : q < i := by
    have hMem := Finset.mem_erase.mp hq
    exact lt_of_le_of_ne (Finset.le_max' S q hMem.2) hMem.1
  have hRight : (familyOcc T i).2.2 = (familyOcc base i).2.2 := by
    let value := fun U : Finset (Fin N) => (signedOcc U i).2.2
    have hFace (U : Finset (Fin N)) (_hU : U ⊆ T) (q : Fin N)
        (hq : q ∈ T \ U) (hRemove : ¬(¬q < i)) : value (insert q U) = value U := by
      have hqi : q < i := by simpa only [not_not] using hRemove
      exact ((hSigned.face U q (Finset.mem_sdiff.mp hq).2 i (ne_of_gt hqi)).after_context hqi).1
    have hFilter : T.filter (fun q => ¬q < i) = base.filter (fun q => ¬q < i) := by
      ext q
      simp only [T, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hq | hq, hKeep⟩
        · exact ⟨hq, hKeep⟩
        · exact False.elim (hKeep (hLeft q hq))
      · rintro ⟨hq, hKeep⟩
        exact ⟨Or.inl hq, hKeep⟩
    have hEq := (finite_subset_locality (fun q : Fin N => ¬q < i) T value hFace
      T (Finset.Subset.refl _)).trans ((congrArg value hFilter).trans
        (finite_subset_locality (fun q : Fin N => ¬q < i) T value hFace base
          Finset.subset_union_left).symm)
    simpa only [value, ((hSigned.side T i).unprocessed hiT).1,
      ((hSigned.side base i).unprocessed hiBase).1] using hEq
  have hActive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiT⟩
  obtain ⟨K, hPeriod⟩ := (hFamily.stage T).fractional i hActive
  have hNormal := (hFamily.face T i hActive).2.1
  rw [hInsert] at hNormal
  obtain ⟨p₀, d₁, d₂, d₃, e₀, middle, tail₀, hDiag⟩ :=
    hSigned.processed_diagram (base ∪ S) i (Finset.mem_union_right base hi)
  obtain ⟨before, between, hMarkersI⟩ := hMarkers i (hS hi)
  obtain ⟨newHead, hNewWord, hInside⟩ :=
    exists_second_guard_with_actual_complement_end_before_guard_end
      m n hm hn hbound r hr hprev (words T) (words (base ∪ S)) (familyRoots T i)
      (hFamily.stage T).canonical ((hFamily.stage T).relator i hActive)
      (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2 K
      ((hFamily.stage T).maximal i hActive) hPeriod
      ((hFamily.stage T).sixteen_periods hActive)
      ((hFamily.stage T).upper_le_n_sub_fortysix hActive) hNormal
      p₀ d₁ d₂ d₃ e₀ (signedRoots (base ∪ S) i) middle tail₀
      (signedOcc (base ∪ S) i)
      (by simpa only [hErase, (hFamily.stage T).period_length i hActive] using hDiag)
      a c ha hc before between tail (hRight.trans hMarkersI)
  have hHead : newHead = outputHead := by
    apply List.append_cancel_right (bs := (List.replicate 15 c.toWord).flatten ++ tail)
    simpa only [List.append_assoc] using hNewWord.symm.trans hWord
  rw [hHead] at hInside
  have hiInside : (signedOcc (base ∪ S) i).1.length +
      (signedOcc (base ∪ S) i).2.1.length <
        (outputHead ++ (List.replicate 15 c.toWord).flatten).length := by
    simpa only [List.length_append, PowerRemainder.length_flatten_replicate] using hInside
  intro j hj
  rcases lt_trichotomy j i with hji | hji | hij
  · have hEnd := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hSigned.side (base ∪ S)
      j).maximal).end_lt_of_start_lt
      (words (base ∪ S)) _ _ _ _ _ _ (hSigned.side (base ∪ S) i).maximal
        (hSigned.ordered (base ∪ S) hji)
    omega
  · simpa only [hji] using hiInside
  · exact hLater j hj (fun q hq => (Finset.le_max' S q hq).trans_lt hij)

section

variable {m n r N M : ℕ} {A B : FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {occ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {left right : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    (h : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words occ roots left right sideOcc sideRoots)
    {F : Fin M → Fin M → Prop} [DecidableRel F]
    {otherLengths : Fin M → ℕ} {otherCores : Fin M → List (Fin m × Bool)}
    {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherOcc otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherRoots otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    (hother : RankCertificationFamilyHypotheses m n r M B F otherLengths otherCores otherCoreRoots
      otherWords otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots)
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words occ roots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    (hOtherSigned : RankCertificationSignedFamilyHypotheses m n r M F otherLengths otherWords
      otherOcc otherRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r - 1 → RankCoreHypotheses m n q triangles)

include h hother hSigned hOtherSigned hm hn hbound hr hprev

/-- Two literal source markers after every selected original side construct
all external guard cuts and strict endpoint bounds. The second family's
cuts are obtained by literal cancellation in the SAME initial prefix.
Neither per-mask output guards nor matching output rows are hypotheses. -/
theorem rank_signed_prefix_cubes_eq_at_bases_of_two_actual_source_guards
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : StrictMono f) (hg : StrictMono g)
    (base : Finset (Fin N)) (otherBase : Finset (Fin M))
    (hDisjoint : ∀ k, f k ∉ base) (hOtherDisjoint : ∀ k, g k ∉ otherBase)
    (a c : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hc : c ^ n ∈ relators n r)
    (P tail otherTail : List (Fin m × Bool))
    (hBase : (words base).toWord = P ++ (List.replicate 15 c.toWord).flatten ++ tail)
    (hOtherBase : (otherWords otherBase).toWord =
      P ++ (List.replicate 15 c.toWord).flatten ++ otherTail)
    (hMarkers : ∀ k, ∃ before between : List (Fin m × Bool),
      (occ base (f k)).2.2 = before ++ (List.replicate 15 a.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail)
    (hInitial : ∀ k, (signedOcc base (f k)).1 = (otherSignedOcc otherBase (g k)).1 ∧
      (signedOcc base (f k)).2.1 = (otherSignedOcc otherBase (g k)).2.1 ∧
      signedRoots base (f k) = otherSignedRoots otherBase (g k)) :
    ∀ T : Finset (Fin K), ∃ common : List (Fin m × Bool),
      (words (T.image f ∪ base)).toWord = common ++ tail ∧
      (otherWords (T.image g ∪ otherBase)).toWord = common ++ otherTail ∧
      (∀ k, (signedOcc (T.image f ∪ base) (f k)).1.length +
        (signedOcc (T.image f ∪ base) (f k)).2.1.length < common.length) ∧
      ∀ k, (signedOcc (T.image f ∪ base) (f k)).1 =
          (otherSignedOcc (T.image g ∪ otherBase) (g k)).1 ∧
        (signedOcc (T.image f ∪ base) (f k)).2.1 =
          (otherSignedOcc (T.image g ∪ otherBase) (g k)).2.1 ∧
        signedRoots (T.image f ∪ base) (f k) =
          otherSignedRoots (T.image g ∪ otherBase) (g k) := by
  classical
  let selected := Finset.univ.image f
  let otherSelected := Finset.univ.image g
  have hSelectedDisjoint : Disjoint selected base := by
    apply Finset.disjoint_left.mpr
    intro i hi
    obtain ⟨k, _hk, rfl⟩ := Finset.mem_image.mp hi
    exact hDisjoint k
  have hOtherSelectedDisjoint : Disjoint otherSelected otherBase := by
    apply Finset.disjoint_left.mpr
    intro i hi
    obtain ⟨k, _hk, rfl⟩ := Finset.mem_image.mp hi
    exact hOtherDisjoint k
  have hSourceMarkers : ∀ i ∈ selected, ∃ before between : List (Fin m × Bool),
      (occ base i).2.2 = before ++ (List.replicate 15 a.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail := by
    intro i hi
    obtain ⟨k, _hk, rfl⟩ := Finset.mem_image.mp hi
    exact hMarkers k
  have hOtherMarkers : ∀ i ∈ otherSelected, ∃ before between : List (Fin m × Bool),
      (otherOcc otherBase i).2.2 = before ++ (List.replicate 15 a.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ otherTail := by
    intro i hi
    obtain ⟨k, _hk, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨before, between, hCut⟩ := hMarkers k
    have hOld := ((hSigned.side base (f k)).unprocessed (hDisjoint k)).1
    have hOtherOld := ((hOtherSigned.side otherBase (g k)).unprocessed (hOtherDisjoint k)).1
    have hWord := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp
      (hSigned.side base (f k)).maximal).2.1
    have hWordOther := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp
      (hOtherSigned.side otherBase (g k)).maximal).2.1
    have hP : P = (signedOcc base (f k)).1 ++ (signedOcc base (f k)).2.1 ++
        before ++ (List.replicate 15 a.toWord).flatten ++ between := by
      apply List.append_cancel_right (bs := (List.replicate 15 c.toWord).flatten ++ tail)
      simpa only [hOld, hCut, List.append_assoc] using hBase.symm.trans hWord
    refine ⟨before, between, ?_⟩
    apply List.append_cancel_left (as :=
      (otherSignedOcc otherBase (g k)).1 ++ (otherSignedOcc otherBase (g k)).2.1)
    simpa only [hOtherBase, hP, (hInitial k).1, (hInitial k).2.1, hOtherOld,
      List.append_assoc] using hWordOther.symm
  have hAt (T : Finset (Fin K)) :=
    rank_certification_guard_and_bounds_at_every_mask_of_two_markers_from_base
      hm hn hbound hr hprev h hSigned base selected hSelectedDisjoint a c ha hc
      P tail hBase hSourceMarkers (T.image f)
      (Finset.image_subset_image (Finset.subset_univ T))
  have hOtherAt (T : Finset (Fin K)) :=
    rank_certification_suffix_guard_at_every_mask_of_markers_from_base
      hm hn hbound hr hprev hother hOtherSigned otherBase otherSelected
      hOtherSelectedDisjoint a c ha P otherTail hOtherBase hOtherMarkers (T.image g)
      (Finset.image_subset_image (Finset.subset_univ T))
  have hGuard (T : Finset (Fin K)) : ∃ Q : List (Fin m × Bool),
      (words (T.image f ∪ base)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ tail := by
    obtain ⟨Q, hQ, _⟩ := hAt T
    exact ⟨Q, by simpa only [Finset.union_comm] using hQ⟩
  have hOtherGuard (T : Finset (Fin K)) : ∃ Q : List (Fin m × Bool),
      (otherWords (T.image g ∪ otherBase)).toWord =
        Q ++ (List.replicate 15 c.toWord).flatten ++ otherTail := by
    simpa only [Finset.union_comm] using hOtherAt T
  have hInside (T : Finset (Fin K)) (Q : List (Fin m × Bool))
      (hQ : (words (T.image f ∪ base)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ tail)
      (k : Fin K) : (signedOcc (T.image f ∪ base) (f k)).1.length +
        (signedOcc (T.image f ∪ base) (f k)).2.1.length <
          (Q ++ (List.replicate 15 c.toWord).flatten).length := by
    obtain ⟨head, hHead, hBound⟩ := hAt T
    have hHeadQ : head = Q := by
      apply List.append_cancel_right (bs := (List.replicate 15 c.toWord).flatten ++ tail)
      have hQ' : (words (base ∪ T.image f)).toWord =
          Q ++ (List.replicate 15 c.toWord).flatten ++ tail := by
        simpa only [Finset.union_comm] using hQ
      simpa only [List.append_assoc] using hHead.symm.trans hQ'
    rw [hHeadQ] at hBound
    have hk : f k ∈ selected := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    simpa only [Finset.union_comm] using hBound (f k) hk
  have hUpper (T : Finset (Fin N)) (i : Fin N) (hi : i ∉ T) :
      (occ T i).2.1.length ≤ (n - 46) * (roots T i).toWord.length :=
    (h.stage T).upper_le_n_sub_fortysix (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
  have hCube := rank_signed_prefix_cubes_eq_of_guarded_suffixes_at_bases
    hSigned hOtherSigned hUpper hm hn hbound hr hprev f g hf hg base otherBase
      hDisjoint hOtherDisjoint c
      (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1
      (relator_not_mem_earlier_of_definition n r (by omega) hr (c ^ n) hc)
      tail otherTail hGuard hOtherGuard hInside P hBase hOtherBase hInitial
  intro T
  obtain ⟨head, hOld, hNew, hMatches⟩ := hCube T
  refine ⟨head ++ (List.replicate 15 c.toWord).flatten, ?_, ?_, ?_, hMatches⟩
  · simpa only [List.append_assoc] using hOld
  · simpa only [List.append_assoc] using hNew
  · exact hInside T head hOld

/-- In the actual held-left corridor, the two guards follow the full
original held label. Completeness in the common prefix fixes every label
index through it in the other word. The preceding theorem then constructs
the complete signed cube, with all output cuts and endpoints retained. -/
theorem rank_signed_initial_prefix_cubes_of_two_guards_after_original_label
    (i : Fin N) (a c : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (P tail otherTail before between : List (Fin m × Bool))
    (hA : A.toWord = P ++ (List.replicate 15 c.toWord).flatten ++ tail)
    (hB : B.toWord = P ++ (List.replicate 15 c.toWord).flatten ++ otherTail)
    (hTail : (occ ∅ i).2.2 = before ++ (List.replicate 15 a.toWord).flatten ++ between ++
      (List.replicate 15 c.toWord).flatten ++ tail) :
    ∃ (hKN : i.val + 1 ≤ N) (hKM : i.val + 1 ≤ M),
      ∀ T : Finset (Fin (i.val + 1)), ∃ common : List (Fin m × Bool),
        (words (T.image (Fin.castLE hKN))).toWord = common ++ tail ∧
        (otherWords (T.image (Fin.castLE hKM))).toWord = common ++ otherTail ∧
        (∀ k, (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN k)).1.length +
          (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN k)).2.1.length < common.length) ∧
        ∀ k, (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN k)).1 =
            (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM k)).1 ∧
          (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN k)).2.1 =
            (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM k)).2.1 ∧
          signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN k) =
            otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM k) := by
  classical
  let common := P ++ (List.replicate 15 c.toWord).flatten
  have hSource : A.toWord = common ++ tail := by simpa only [common, List.append_assoc] using hA
  have hTarget : B.toWord = common ++ otherTail := by simpa only [common, List.append_assoc] using
      hB
  have hActive (q : Fin N) : q ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hWord (q : Fin N) : A.toWord = (occ ∅ q).1 ++ (occ ∅ q).2.1 ++ (occ ∅ q).2.2 := by
    simpa only [h.source] using
      ((isMaximalRankOccurrence_iff n r _ _ _ _).mp ((h.stage ∅).maximal q (hActive q))).2.1
  have hcPos : 0 < c.toWord.length := List.length_pos_iff.mpr (fun he =>
    (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp he))
  have hInsideI : (occ ∅ i).1.length + (occ ∅ i).2.1.length < common.length := by
    have hLen := congrArg List.length ((hWord i).symm.trans hA)
    simp only [common, hTail, List.length_append, PowerRemainder.length_flatten_replicate] at hLen ⊢
    omega
  obtain ⟨otherI, _rest, hValue, _hCommon, _hOldTail, _hMark, _hRoot, _hPeriod⟩ :=
    rank_original_label_value_in_common_prefix h hother hm hn hbound hprev
      common tail otherTail hSource hTarget i hInsideI
  have hKN : i.val + 1 ≤ N := by omega
  have hKM : i.val + 1 ≤ M := by have := otherI.isLt; omega
  let f : Fin (i.val + 1) → Fin N := Fin.castLE hKN
  let g : Fin (i.val + 1) → Fin M := Fin.castLE hKM
  have hBefore (k : Fin (i.val + 1)) : f k ≤ i := by
    change k.val ≤ i.val
    omega
  have hEnds (k : Fin (i.val + 1)) :
      (occ ∅ (f k)).1.length + (occ ∅ (f k)).2.1.length ≤
        (occ ∅ i).1.length + (occ ∅ i).2.1.length := by
    rcases eq_or_lt_of_le (hBefore k) with heq | hlt
    · simp only [heq]
      exact le_rfl
    · exact (show IsMaximalRankOccurrence _ _ _ _ _ _ from (h.stage ∅).maximal (f k)
        (hActive _)).end_lt_of_start_lt
        (words ∅) _ _ _ _ _ _ ((h.stage ∅).maximal i (hActive i)) (h.ordered hlt) |>.le
  have hInitial (k : Fin (i.val + 1)) :
      (signedOcc ∅ (f k)).1 = (otherSignedOcc ∅ (g k)).1 ∧
      (signedOcc ∅ (f k)).2.1 = (otherSignedOcc ∅ (g k)).2.1 ∧
      signedRoots ∅ (f k) = otherSignedRoots ∅ (g k) := by
    obtain ⟨target, rest, hIndex, _hCommon, _hOldTail, hMatch, hRoot, _hLength⟩ :=
      rank_original_label_value_in_common_prefix h hother hm hn hbound hprev
        common tail otherTail hSource hTarget (f k) ((hEnds k).trans_lt hInsideI)
    have hEq : target = g k := by
      apply Fin.ext
      exact hIndex
    rw [hEq] at hMatch hRoot
    have hOld := (hSigned.side ∅ (f k)).unprocessed (Finset.notMem_empty _)
    have hOtherOld := (hOtherSigned.side ∅ (g k)).unprocessed (Finset.notMem_empty _)
    refine ⟨?_, ?_, ?_⟩
    · rw [hOld.1, hOtherOld.1, hMatch]
    · rw [hOld.1, hOtherOld.1, hMatch]
    · rw [hOld.2, hOtherOld.2]
      exact hRoot.symm
  have hMarkers (k : Fin (i.val + 1)) : ∃ p between' : List (Fin m × Bool),
      (occ ∅ (f k)).2.2 = p ++ (List.replicate 15 a.toWord).flatten ++ between' ++
        (List.replicate 15 c.toWord).flatten ++ tail := by
    obtain ⟨gap, hGap⟩ := exists_tail_cut_after_prefix_boundary
      ((occ ∅ i).1 ++ (occ ∅ i).2.1) (occ ∅ i).2.2
      (occ ∅ (f k)).1 (occ ∅ (f k)).2.1 (occ ∅ (f k)).2.2
      (by simpa only [List.append_assoc] using (hWord i).symm.trans (hWord (f k)))
      (by simpa only [List.length_append] using hEnds k)
    refine ⟨gap ++ before, between, ?_⟩
    simpa only [hTail, List.append_assoc] using hGap
  have hCube := rank_signed_prefix_cubes_eq_at_bases_of_two_actual_source_guards
    h hother hSigned hOtherSigned hm hn hbound hr hprev f g
      (Fin.strictMono_castLE hKN) (Fin.strictMono_castLE hKM) ∅ ∅
      (by simp) (by simp) a c ha hc P tail otherTail
      (by simpa only [h.source] using hA) (by simpa only [hother.source] using hB)
      hMarkers hInitial
  exact ⟨hKN, hKM, by simpa only [f, g, Finset.union_empty] using hCube⟩

/-- The final left correction cap is separately fifteen-free. Hence the
last two of three displayed corridor guards lie in the SAME original left
tail, beyond the full original held body. The actual source cut constructs
the common input prefix and the preceding theorem constructs all its cubes. -/
theorem rank_signed_initial_prefix_cubes_of_three_guards_in_actual_left_corridor
    (i : Fin N) (a b c : FreeGroup (Fin m))
    (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (L Q R inputTail lostPrefix leftTail cap between₁ between₂ : List (Fin m × Bool))
    (hA : A.toWord = L ++ Q ++ R) (hB : B.toWord = L ++ inputTail)
    (hL : L = (occ ∅ i).1 ++ (occ ∅ i).2.1 ++ lostPrefix ++ leftTail)
    (hAvoid : ¬(List.replicate 15 a.toWord).flatten <:+: cap)
    (hThree : (List.replicate 15 a.toWord).flatten ++ between₁ ++
      (List.replicate 15 b.toWord).flatten ++ between₂ ++
      (List.replicate 15 c.toWord).flatten <:+: cap ++ leftTail) :
    ∃ (after : List (Fin m × Bool)) (hKN : i.val + 1 ≤ N) (hKM : i.val + 1 ≤ M),
      after <:+ leftTail ∧
      ∀ T : Finset (Fin (i.val + 1)), ∃ common : List (Fin m × Bool),
        (words (T.image (Fin.castLE hKN))).toWord = common ++ (after ++ Q ++ R) ∧
        (otherWords (T.image (Fin.castLE hKM))).toWord = common ++ (after ++ inputTail) ∧
        (∀ k, (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN k)).1.length +
          (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN k)).2.1.length < common.length) ∧
        ∀ k, (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN k)).1 =
            (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM k)).1 ∧
          (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN k)).2.1 =
            (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM k)).2.1 ∧
          signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN k) =
            otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM k) := by
  obtain ⟨before, after, hThreeWord⟩ := hThree
  obtain ⟨rest, _hCapCut, _hRestNe, hLeftTail⟩ :=
    second_guard_retained_after_avoiding_prefix cap leftTail before
      (List.replicate 15 a.toWord).flatten between₁
      (List.replicate 15 b.toWord).flatten
      (between₂ ++ (List.replicate 15 c.toWord).flatten ++ after)
      (by simpa only [List.append_assoc] using hThreeWord.symm) hAvoid
  let P := (occ ∅ i).1 ++ (occ ∅ i).2.1 ++ lostPrefix ++ rest ++ between₁ ++
    (List.replicate 15 b.toWord).flatten ++ between₂
  have hSharedL : L = P ++ (List.replicate 15 c.toWord).flatten ++ after := by
    rw [hL, hLeftTail]
    simp only [P, List.append_assoc]
  have hSourceTail : (occ ∅ i).2.2 = lostPrefix ++ leftTail ++ Q ++ R := by
    have hiActive : i ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
    have hWordI := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp
      ((h.stage ∅).maximal i hiActive)).2.1
    rw [h.source] at hWordI
    apply List.append_cancel_left (as := (occ ∅ i).1 ++ (occ ∅ i).2.1)
    simpa only [hL, List.append_assoc] using hWordI.symm.trans hA
  have hMarkers : (occ ∅ i).2.2 =
      (lostPrefix ++ rest ++ between₁) ++ (List.replicate 15 b.toWord).flatten ++ between₂ ++
        (List.replicate 15 c.toWord).flatten ++ (after ++ Q ++ R) := by
    simpa only [hLeftTail, List.append_assoc] using hSourceTail
  obtain ⟨hKN, hKM, hCube⟩ := rank_signed_initial_prefix_cubes_of_two_guards_after_original_label
    h hother hSigned hOtherSigned hm hn hbound hr hprev i b c hb hc
      P (after ++ Q ++ R) (after ++ inputTail) (lostPrefix ++ rest ++ between₁) between₂
      (by simpa only [hSharedL, List.append_assoc] using hA)
      (by simpa only [hSharedL, List.append_assoc] using hB) hMarkers
  refine ⟨after, hKN, hKM, ?_, hCube⟩
  exact ⟨rest ++ between₁ ++ (List.replicate 15 b.toWord).flatten ++ between₂ ++
    (List.replicate 15 c.toWord).flatten,
    by simpa only [List.append_assoc] using hLeftTail.symm⟩

end

end BurnsideX.Proof
