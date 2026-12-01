/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CoherentCorrectionGapPosition

/-! # The position of a full gap on the outside of a winner -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable {m n s N : ℕ} {A : FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hFamily hSigned

theorem rank_signed_full_gap_iff_of_outside_face
    (T : Finset (Fin N)) (i j k : Fin N) (hij : i < j) (hk : k ∉ T)
    (hOutside : k < i ∨ j < k) (G : List (Fin m × Bool)) :
    ((signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G ↔
      (signedOcc (insert k T) j).1 = (signedOcc (insert k T) i).1 ++
        (signedOcc (insert k T) i).2.1 ++ G) := by
  have hTailGap (U : Finset (Fin N)) :
      (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ G ↔
        (signedOcc U i).2.2 = G ++ (signedOcc U j).2.1 ++ (signedOcc U j).2.2 := by
    have hWordI := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side U i).maximal).2.1
    have hWordJ := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side U j).maximal).2.1
    constructor
    · intro hGap
      apply List.append_cancel_left (as := (signedOcc U i).1 ++ (signedOcc U i).2.1)
      simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
    · intro hGap
      apply List.append_cancel_right (bs := (signedOcc U j).2.1 ++ (signedOcc U j).2.2)
      simpa only [hGap, List.append_assoc] using hWordJ.symm.trans hWordI
  rcases hOutside with hki | hjk
  · have hkj := hki.trans hij
    have hNonedge : ¬E k j := by
      intro hEdge
      rcases (hFamily.graph k j).mp hEdge with hCover | hCover
      · have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hCover)
        change k.val + 1 = j.val at hStep
        change k.val < i.val at hki
        change i.val < j.val at hij
        omega
      · exact lt_asymm hkj hCover.lt
    have hFaceI := hSigned.face T k hk i (ne_of_gt hki)
    have hFaceJ := hSigned.face T k hk j (ne_of_gt hkj)
    rw [hTailGap T, hTailGap (insert k T), (hFaceI.after_context hki).1,
      (hFaceJ.after_context hkj).1, (hFaceJ.noninteracting hNonedge).1]
  · have hik := hij.trans hjk
    have hNonedge : ¬E k i := by
      intro hEdge
      rcases (hFamily.graph k i).mp hEdge with hCover | hCover
      · exact lt_asymm hik hCover.lt
      · have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hCover)
        change i.val + 1 = k.val at hStep
        change i.val < j.val at hij
        change j.val < k.val at hjk
        omega
    have hFaceI := hSigned.face T k hk i (ne_of_lt hik)
    have hFaceJ := hSigned.face T k hk j (ne_of_lt hjk)
    rw [(hFaceI.before_context hik).1, (hFaceJ.before_context hjk).1,
      (hFaceI.noninteracting hNonedge).1]

theorem rank_signed_gap_with_coherent_original_source_position
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∈ T) (hj : j ∈ T) (hij : i < j)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k)
    (hOriginalLong : 47 * (signedRoots ∅ j).toWord.length ≤ (signedOcc ∅ j).2.1.length)
    (hLeftLong : 47 * (signedRoots (T.filter (fun k => k ≤ i)) i).toWord.length ≤
      (signedOcc (T.filter (fun k => k ≤ i)) i).2.1.length)
    (M G : List (Fin m × Bool))
    (hSourceGap : (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ M)
    (hFinalGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G) :
    ∃ P Z S before after : List (Fin m × Bool),
      M = before ++ Z ++ after ∧ G = P ++ Z ++ S ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: P) ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: S) ∧
      (Z ≠ [] → (words (T.filter (fun k => k ≤ i))).toWord =
        (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ P ++ Z ++ after ++
          (signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2) := by
  classical
  let base := T.filter (fun k => k < i)
  let left := insert i base
  let pair := insert j left
  have hiBase : i ∉ base := by simp only [base, Finset.mem_filter, lt_self_iff_false, and_false,
      not_false_eq_true]
  have hjBase : j ∉ base := by
    intro h
    exact (not_lt_of_ge hij.le) (Finset.mem_filter.mp h).2
  have hLeftEq : T.filter (fun k => k ≤ i) = left := by
    ext k
    simp only [Finset.mem_filter, left, base, Finset.mem_insert]
    constructor
    · intro h
      rcases lt_or_eq_of_le h.2 with hlt | heq
      · exact Or.inr ⟨h.1, hlt⟩
      · exact Or.inl heq
    · rintro (rfl | h)
      · exact ⟨hi, le_rfl⟩
      · exact ⟨h.1, h.2.le⟩
  have hPairEq : T.filter (fun k => k ≤ j) = pair := by
    ext k
    simp only [Finset.mem_filter, pair, left, base, Finset.mem_insert]
    constructor
    · intro h
      rcases hNoInterior k h.1 with hki | hjk
      · rcases lt_or_eq_of_le hki with hlt | heq
        · exact Or.inr (Or.inr ⟨h.1, hlt⟩)
        · exact Or.inr (Or.inl heq)
      · exact Or.inl (le_antisymm h.2 hjk)
    · rintro (rfl | rfl | h)
      · exact ⟨hj, le_rfl⟩
      · exact ⟨hi, hij.le⟩
      · exact ⟨h.1, h.2.le.trans hij.le⟩
  have hNonedgeLeft (k : Fin N) (hki : k < i) : ¬E k j := by
    intro hEdge
    rcases (hFamily.graph k j).mp hEdge with hCover | hCover
    · have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hCover)
      change k.val + 1 = j.val at hStep
      change k.val < i.val at hki
      change i.val < j.val at hij
      omega
    · exact lt_asymm (hki.trans hij) hCover.lt
  have hNonedgeRight (k : Fin N) (hjk : j < k) : ¬E k i := by
    intro hEdge
    rcases (hFamily.graph k i).mp hEdge with hCover | hCover
    · exact lt_asymm (hij.trans hjk) hCover.lt
    · have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hCover)
      change i.val + 1 = k.val at hStep
      change i.val < j.val at hij
      change j.val < k.val at hjk
      omega
  have hBaseGapLocal := finite_subset_locality (fun _ : Fin N => False) base
    (fun U => (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ M)
    (fun U _ k hk _ => by
      exact propext (rank_signed_full_gap_iff_of_outside_face hFamily hSigned U i j k hij
        (Finset.mem_sdiff.mp hk).2
        (Or.inl (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2) M).symm)
    base (Finset.Subset.refl base)
  have hBaseGap : (signedOcc base j).1 = (signedOcc base i).1 ++ (signedOcc base i).2.1 ++ M := by
    rw [hBaseGapLocal]
    simpa only [Finset.filter_false] using hSourceGap
  have hRightLocal := finite_subset_locality (fun _ : Fin N => False) base
    (fun U => ((signedOcc U j).2.1, (signedOcc U j).2.2))
    (fun U _ k hk _ => by
      have hki := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
      have hFace := hSigned.face U k (Finset.mem_sdiff.mp hk).2 j (ne_of_gt (hki.trans hij))
      exact Prod.ext (hFace.noninteracting (hNonedgeLeft k hki)).1
        (hFace.after_context (hki.trans hij)).1)
    base (Finset.Subset.refl base)
  have hBodyJ : (signedOcc base j).2.1 = (signedOcc ∅ j).2.1 := by
    simpa only [Finset.filter_false] using congrArg Prod.fst hRightLocal
  have hRightJ : (signedOcc base j).2.2 = (signedOcc ∅ j).2.2 := by
    simpa only [Finset.filter_false] using congrArg Prod.snd hRightLocal
  have hPairGapLocal := finite_subset_locality (fun k : Fin N => k ≤ j) T
    (fun U => (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ G)
    (fun U _ k hk hNot => by
      exact propext (rank_signed_full_gap_iff_of_outside_face hFamily hSigned U i j k hij
        (Finset.mem_sdiff.mp hk).2 (Or.inr (lt_of_not_ge hNot)) G).symm)
    T (Finset.Subset.refl T)
  have hPairGap : (signedOcc pair j).1 = (signedOcc pair i).1 ++ (signedOcc pair i).2.1 ++ G := by
    rw [hPairGapLocal, hPairEq] at hFinalGap
    exact hFinalGap
  have hPrefixLocal := finite_subset_locality (fun k : Fin N => k ≤ j) T
    (fun U => ((signedOcc U i).1, (signedOcc U i).2.1))
    (fun U _ k hk hNot => by
      have hjk := lt_of_not_ge hNot
      have hFace := hSigned.face U k (Finset.mem_sdiff.mp hk).2 i (ne_of_lt (hij.trans hjk))
      exact Prod.ext (hFace.before_context (hij.trans hjk)).1
        (hFace.noninteracting (hNonedgeRight k hjk)).1)
    T (Finset.Subset.refl T)
  have hLeftI : (signedOcc T i).1 = (signedOcc pair i).1 := by
    simpa only [hPairEq] using congrArg Prod.fst hPrefixLocal
  have hBodyI : (signedOcc T i).2.1 = (signedOcc pair i).2.1 := by
    simpa only [hPairEq] using congrArg Prod.snd hPrefixLocal
  have hLeftLong' : 47 * (signedRoots left i).toWord.length ≤ (signedOcc left i).2.1.length := by
    simpa only [hLeftEq] using hLeftLong
  by_cases hMiddle : ∃ Gleft : List (Fin m × Bool),
      (signedOcc left j).1 = (signedOcc left i).1 ++ (signedOcc left i).2.1 ++ Gleft
  · obtain ⟨Gleft, hGleft⟩ := hMiddle
    have hTargetLong : 47 * (signedRoots base j).toWord.length ≤ (signedOcc base j).2.1.length := by
      simpa only [hBodyJ, (hSigned.side base j).period_length, (hSigned.side ∅ j).period_length]
        using hOriginalLong
    obtain ⟨P, Z, S, before, after, hM, hG, hP, hS, hCoherent⟩ :=
      rank_signed_two_held_gap_with_coherent_source_position hm hn hbound hs hprev
        hFamily hSigned base i j hiBase hjBase hij hTargetLong hLeftLong'
          M Gleft G hBaseGap hGleft hPairGap
    refine ⟨P, Z, S, before, after, hM, hG, hP, hS, ?_⟩
    intro hZ
    simpa only [hLeftEq, hLeftI, hBodyI, hBodyJ, hRightJ] using hCoherent hZ
  · obtain ⟨Z, S, hG, hZ, hS⟩ :=
      rank_signed_left_gap_has_old_factor_and_one_free_cap hm hn hbound hs hprev
        hFamily hSigned left i j
          (by simp only [left, Finset.mem_insert]; exact not_or.mpr ⟨hij.ne.symm, hjBase⟩)
          hij hLeftLong' []
          (fun M' hM' => False.elim (hMiddle ⟨M', hM'⟩)) G hPairGap
    have hZEmpty : Z = [] := List.length_eq_zero_iff.mp (by
      have hLen := hZ.length_le
      simp only [List.length_nil] at hLen
      omega)
    refine ⟨[], [], S, [], M, ?_, ?_, ?_, hS, ?_⟩
    · simp only [List.nil_append]
    · simpa only [hZEmpty, List.nil_append] using hG
    · intro b hb hSub
      have hLen := hSub.length_le
      have hPos : 0 < b.toWord.length := List.length_pos_iff.mpr (fun h =>
        (root_properties_of_pow_mem_relators n s (by omega) hs b hb).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp h))
      simp only [PowerRemainder.length_flatten_replicate, List.length_nil] at hLen
      omega
    · intro h
      exact False.elim (h rfl)

end BurnsideX.Proof
