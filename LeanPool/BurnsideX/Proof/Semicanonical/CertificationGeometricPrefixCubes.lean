/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationOriginalWindowLabels
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSeparatedGuardBounds
public import LeanPool.BurnsideX.ART.Word.SeparatedMarkerCopies

/-! # Actual two-family prefix cubes from original separated-marker geometry -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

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
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 2 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r - 1 → RankCoreHypotheses m n q triangles)

include h hother hSigned hOtherSigned hm hn hbound hr hprev

/-- Physical original two-marker cuts construct the complete matched
original window, all actual guard profiles and all strict endpoint bounds.
The finite signed cubes then agree literally. No per-mask guard, bound,
row comparison or initial-label correspondence is assumed. -/
theorem rank_signed_prefix_cubes_eq_of_original_separated_marker_geometry
    (first c a : FreeGroup (Fin m)) (hFirst : first ^ n ∈ relators n r)
    (hc : c ^ n ∈ relators n r) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (r - 1) a)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (initial between tail otherTail : List (Fin m × Bool)) (Nspan : ℕ)
    (hA : A.toWord = initial ++ (List.replicate 15 first.toWord).flatten ++ between ++
      (List.replicate 15 c.toWord).flatten ++ tail)
    (hB : B.toWord = initial ++ (List.replicate 15 first.toWord).flatten ++ between ++
      (List.replicate 15 c.toWord).flatten ++ otherTail)
    (hSpan : between ++ (List.replicate 15 c.toWord).flatten <:+:
      (List.replicate Nspan a.toWord).flatten)
    (hLong : 2 * a.toWord.length ≤ (between ++ (List.replicate 15 c.toWord).flatten).length)
    (K : ℕ) (hKN : K ≤ N)
    (hEnd : ∀ q : Fin K, (occ ∅ (Fin.castLE hKN q)).1.length +
      (occ ∅ (Fin.castLE hKN q)).2.1.length ≤ initial.length) :
    ∃ hKM : K ≤ M, ∀ T : Finset (Fin K), ∃ outputHead : List (Fin m × Bool),
      (words (T.image (Fin.castLE hKN))).toWord =
        outputHead ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
      (otherWords (T.image (Fin.castLE hKM))).toWord =
        outputHead ++ (List.replicate 15 c.toWord).flatten ++ otherTail ∧
      ∀ q : Fin K,
        (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).1 =
          (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).1 ∧
        (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).2.1 =
          (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).2.1 ∧
        signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN q) =
          otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM q) := by
  classical
  let f : Fin K → Fin N := Fin.castLE hKN
  let basePrefix := initial ++ (List.replicate 15 first.toWord).flatten ++ between
  let common := basePrefix ++ (List.replicate 15 c.toWord).flatten
  have hAcommon : A.toWord = common ++ tail := by simpa only [common, basePrefix,
      List.append_assoc] using hA
  have hBcommon : B.toWord = common ++ otherTail := by simpa only [common, basePrefix,
      List.append_assoc] using hB
  have hFirstPos : 0 < first.toWord.length := List.length_pos_iff.mpr (fun heq =>
    (root_properties_of_pow_mem_relators n r (by omega) (by omega) first hFirst).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp heq))
  have hMatch (q : Fin K) : ∃ j : Fin M, j.val = q.val ∧
      (otherOcc ∅ j).1 = (occ ∅ (f q)).1 ∧
      (otherOcc ∅ j).2.1 = (occ ∅ (f q)).2.1 ∧
      otherRoots ∅ j = roots ∅ (f q) ∧ otherLengths j = lengths (f q) := by
    have hi : (occ ∅ (f q)).1.length + (occ ∅ (f q)).2.1.length < common.length := by
      have he : (occ ∅ (f q)).1.length + (occ ∅ (f q)).2.1.length ≤ initial.length := hEnd q
      simp only [common, basePrefix, List.length_append, PowerRemainder.length_flatten_replicate]
      omega
    obtain ⟨j, rest, hval, _hcommon, _htail, hj, hroot, hlen⟩ :=
      rank_original_label_value_in_common_prefix h hother hm hn hbound hprev common tail otherTail
        hAcommon hBcommon (f q) hi
    exact ⟨j, hval, by rw [hj], by rw [hj], hroot, hlen⟩
  have hKM : K ≤ M := by
    by_cases hK : K = 0
    · omega
    obtain ⟨j, hj, _hrest⟩ := hMatch ⟨K - 1, by omega⟩
    change j.val = K - 1 at hj
    have hjM := j.isLt
    omega
  let g : Fin K → Fin M := Fin.castLE hKM
  have hInitial (q : Fin K) : (otherOcc ∅ (g q)).1 = (occ ∅ (f q)).1 ∧
      (otherOcc ∅ (g q)).2.1 = (occ ∅ (f q)).2.1 ∧
      otherRoots ∅ (g q) = roots ∅ (f q) := by
    obtain ⟨j, hj, hleft, hbody, hroot, _hlen⟩ := hMatch q
    have hjg : j = g q := Fin.ext hj
    rw [hjg] at hleft hbody hroot
    exact ⟨hleft, hbody, hroot⟩
  have hOtherEnd (q : Fin K) : (otherOcc ∅ (g q)).1.length +
      (otherOcc ∅ (g q)).2.1.length ≤ initial.length := by
    rw [(hInitial q).1, (hInitial q).2.1]
    exact hEnd q
  have hMarkers : ∀ i ∈ Finset.univ.image f, ∃ P,
      (occ ∅ i).2.2 = P ++ (List.replicate 15 first.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail := by
    intro i hi
    obtain ⟨q, _hq, rfl⟩ := Finset.mem_image.mp hi
    have hw : A.toWord = (occ ∅ (f q)).1 ++ (occ ∅ (f q)).2.1 ++ (occ ∅ (f q)).2.2 := by
      have hx := ((isMaximalRankOccurrence_iff n r (words ∅) _ _ _).mp
        ((h.stage ∅).maximal (f q) (by simp))).2.1
      simpa only [h.source] using hx
    obtain ⟨P, hP⟩ := exists_tail_cut_after_prefix_boundary initial
      ((List.replicate 15 first.toWord).flatten ++ between ++ (List.replicate 15 c.toWord).flatten
          ++ tail)
      (occ ∅ (f q)).1 (occ ∅ (f q)).2.1 (occ ∅ (f q)).2.2
      (by simpa only [List.append_assoc] using hA.symm.trans hw) (hEnd q)
    exact ⟨P, by simpa only [List.append_assoc] using hP⟩
  have hOtherMarkers : ∀ i ∈ Finset.univ.image g, ∃ P,
      (otherOcc ∅ i).2.2 = P ++ (List.replicate 15 first.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ otherTail := by
    intro i hi
    obtain ⟨q, _hq, rfl⟩ := Finset.mem_image.mp hi
    have hw : B.toWord = (otherOcc ∅ (g q)).1 ++ (otherOcc ∅ (g q)).2.1 ++ (otherOcc ∅
        (g q)).2.2 := by
      have hx := ((isMaximalRankOccurrence_iff n r (otherWords ∅) _ _ _).mp
        ((hother.stage ∅).maximal (g q) (by simp))).2.1
      simpa only [hother.source] using hx
    obtain ⟨P, hP⟩ := exists_tail_cut_after_prefix_boundary initial
      ((List.replicate 15 first.toWord).flatten ++ between ++ (List.replicate 15 c.toWord).flatten
          ++ otherTail)
      (otherOcc ∅ (g q)).1 (otherOcc ∅ (g q)).2.1 (otherOcc ∅ (g q)).2.2
      (by simpa only [List.append_assoc] using hB.symm.trans hw) (hOtherEnd q)
    exact ⟨P, by simpa only [List.append_assoc] using hP⟩
  have hGuards := rank_certification_guard_and_bounds_at_every_mask_of_original_markers
    hm hn hbound hr hprev h hSigned (Finset.univ.image f) first c a hFirst ha hcan hnot
    basePrefix between tail Nspan (by simpa only [basePrefix, List.append_assoc] using hA)
    hMarkers hSpan hLong
  have hOtherGuards := rank_certification_guard_and_bounds_at_every_mask_of_original_markers
    hm hn hbound hr hprev hother hOtherSigned (Finset.univ.image g) first c a hFirst ha hcan hnot
    basePrefix between otherTail Nspan (by simpa only [basePrefix, List.append_assoc] using hB)
    hOtherMarkers hSpan hLong
  have hSubset (T : Finset (Fin K)) : T.image f ⊆ Finset.univ.image f :=
    Finset.image_subset_image (Finset.subset_univ T)
  have hOtherSubset (T : Finset (Fin K)) : T.image g ⊆ Finset.univ.image g :=
    Finset.image_subset_image (Finset.subset_univ T)
  refine ⟨hKM, ?_⟩
  exact rank_signed_prefix_cubes_eq_of_guarded_suffixes hSigned hOtherSigned
    (by intro T i hi; exact (h.stage T).upper_le_n_sub_fortysix (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, hi⟩))
    hm hn hbound (by omega) hprev f g (Fin.strictMono_castLE hKN) (Fin.strictMono_castLE hKM)
    c (root_properties_of_pow_mem_relators n r (by omega) (by omega) c hc).1
    (relator_not_mem_earlier_of_definition n r (by omega) (by omega) (c ^ n) hc)
    tail otherTail
    (by intro T; obtain ⟨Q, hQ, _hb⟩ := hGuards (T.image f) (hSubset T); exact ⟨Q, hQ⟩)
    (by intro T; obtain ⟨Q, hQ, _hb⟩ := hOtherGuards (T.image g) (hOtherSubset T); exact ⟨Q, hQ⟩)
    (by
      intro T Q hQ q
      obtain ⟨Q', hQ', hb⟩ := hGuards (T.image f) (hSubset T)
      have hbound := hb (f q) (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)
      have hlen := congrArg List.length (hQ'.symm.trans hQ)
      simp only [List.length_append] at hlen hbound ⊢
      omega)
    basePrefix
    (by simpa only [h.source, basePrefix, List.append_assoc] using hA)
    (by simpa only [hother.source, basePrefix, List.append_assoc] using hB)
    (by
      intro q
      have hs := (hSigned.side ∅ (f q)).unprocessed (by simp)
      have ht := (hOtherSigned.side ∅ (g q)).unprocessed (by simp)
      simpa only [hs.1, hs.2, ht.1, ht.2] using
        ⟨(hInitial q).1.symm, (hInitial q).2.1.symm, (hInitial q).2.2.symm⟩)

end

end BurnsideX.Proof
