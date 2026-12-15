/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationPrefixBoundaryLabels

/-! # The exact last original label at an actual prefix boundary -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r K M : ℕ} {C A : FreeGroup (Fin m)}
    {E : Fin (K + 1) → Fin (K + 1) → Prop} [DecidableRel E]
    {lengths : Fin (K + 1) → ℕ} {cores : Fin (K + 1) → List (Fin m × Bool)}
    {coreRoots : Fin (K + 1) → FreeGroup (Fin m)}
    {words : Finset (Fin (K + 1)) → FreeGroup (Fin m)}
    {occ sideOcc : Finset (Fin (K + 1)) → Fin (K + 1) →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots sideRoots : Finset (Fin (K + 1)) → Fin (K + 1) → FreeGroup (Fin m)}
    {left right : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool)}
    (h : RankCertificationFamilyHypotheses m n r (K + 1) C E lengths cores coreRoots
      words occ roots left right sideOcc sideRoots)
    {F : Fin M → Fin M → Prop} [DecidableRel F]
    {otherLengths : Fin M → ℕ} {otherCores : Fin M → List (Fin m × Bool)}
    {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherOcc otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherRoots otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    (hother : RankCertificationFamilyHypotheses m n r M A F otherLengths otherCores otherCoreRoots
      otherWords otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r - 1 → RankCoreHypotheses m n q triangles)

include h hother hm hn hbound hprev

/-- The first omitted ambient mark either covers the whole final source
tail periodically or cuts it into an actual gap followed by a periodic
tail. Every next ambient label lies beyond that SAME gap. -/
theorem rank_prefix_original_last_tail_cuts
    (hprefix : C.toWord <+: A.toWord) :
    ∃ hKM : K + 1 ≤ M,
      (∀ q : Fin K,
        (otherOcc ∅ (Fin.castLE hKM q.castSucc)).1 = (occ ∅ q.castSucc).1 ∧
        (otherOcc ∅ (Fin.castLE hKM q.castSucc)).2.1 = (occ ∅ q.castSucc).2.1 ∧
        otherRoots ∅ (Fin.castLE hKM q.castSucc) = roots ∅ q.castSucc) ∧
      (otherOcc ∅ (Fin.castLE hKM (Fin.last K))).1 = (occ ∅ (Fin.last K)).1 ∧
      otherRoots ∅ (Fin.castLE hKM (Fin.last K)) = roots ∅ (Fin.last K) ∧
      (occ ∅ (Fin.last K)).2.1 <+: (otherOcc ∅ (Fin.castLE hKM (Fin.last K))).2.1 ∧
      ((occ ∅ (Fin.last K)).2.2 = [] ∨
        (otherOcc ∅ (Fin.castLE hKM (Fin.last K))).2.1 = (occ ∅ (Fin.last K)).2.1 ∧
        ((∃ c : FreeGroup (Fin m), ∃ J : ℕ, c ^ n ∈ relators n r ∧
          (occ ∅ (Fin.last K)).2.2 <:+: (List.replicate J c.toWord).flatten) ∨
        ∃ G w newTail : List (Fin m × Bool), ∃ c : FreeGroup (Fin m), ∃ J : ℕ,
          (occ ∅ (Fin.last K)).2.2 = G ++ w ∧
          (otherOcc ∅ (Fin.castLE hKM (Fin.last K))).2.2 = G ++ newTail ∧
          c ^ n ∈ relators n r ∧ w <:+: (List.replicate J c.toWord).flatten ∧
          ∀ next : Fin M, Fin.castLE hKM (Fin.last K) ⋖ next →
            ∃ after : List (Fin m × Bool), (otherOcc ∅ next).1 =
              (otherOcc ∅ (Fin.castLE hKM (Fin.last K))).1 ++
              (otherOcc ∅ (Fin.castLE hKM (Fin.last K))).2.1 ++ G ++ after)) := by
  classical
  obtain ⟨hKM, hBefore, hStart, hRoot, hBodyPrefix, hCases⟩ :=
    rank_original_last_label_of_prefix h hother hm hn hbound hprev hprefix
  refine ⟨hKM, hBefore, hStart, hRoot, hBodyPrefix, ?_⟩
  rcases hCases with hEmpty | hBody
  · exact Or.inl hEmpty
  apply Or.inr
  refine ⟨hBody, ?_⟩
  let i := Fin.last K
  let j := Fin.castLE hKM i
  have hStartJ : (otherOcc ∅ j).1 = (occ ∅ i).1 := hStart
  have hBodyJ : (otherOcc ∅ j).2.1 = (occ ∅ i).2.1 := hBody
  have hactive (q : Fin (K + 1)) : q ∈ Finset.univ \ (∅ : Finset (Fin (K + 1))) := by simp
  have hotherActive (q : Fin M) : q ∈ Finset.univ \ (∅ : Finset (Fin M)) := by simp
  have hmax : IsMaximalRankOccurrence n r C (occ ∅ i).1 (occ ∅ i).2.1 (occ ∅ i).2.2 := by
    simpa only [h.source] using (h.stage ∅).maximal i (hactive i)
  have hotherMax (q : Fin M) :
      IsMaximalRankOccurrence n r A (otherOcc ∅ q).1 (otherOcc ∅ q).2.1 (otherOcc ∅ q).2.2 := by
    simpa only [hother.source] using (hother.stage ∅).maximal q (hotherActive q)
  have hwordC := ((isMaximalRankOccurrence_iff n r C _ _ _).mp hmax).2.1
  have hwordJ := ((isMaximalRankOccurrence_iff n r A _ _ _).mp (hotherMax j)).2.1
  obtain ⟨tail, hTail⟩ := hprefix
  have hSourcePrefix : C.toWord <+: A.toWord := ⟨tail, hTail⟩
  have hwordA : A.toWord = C.toWord ++ tail := hTail.symm
  have hfull : A.toWord = (occ ∅ i).1 ++ (occ ∅ i).2.1 ++ (occ ∅ i).2.2 ++ tail := by
    rw [hwordA, hwordC]
  have hRight : (otherOcc ∅ j).2.2 = (occ ∅ i).2.2 ++ tail := by
    apply List.append_cancel_left (as := (occ ∅ i).1 ++ (occ ∅ i).2.1)
    simpa only [hStartJ, hBodyJ, List.append_assoc] using hwordJ.symm.trans hfull
  have hEmptyGap
      (hNext : ∀ next : Fin M, j ⋖ next → C.toWord <+: (otherOcc ∅ next).1) :
      ∃ G w newTail : List (Fin m × Bool), ∃ c : FreeGroup (Fin m), ∃ J : ℕ,
        (occ ∅ i).2.2 = G ++ w ∧ (otherOcc ∅ j).2.2 = G ++ newTail ∧
        c ^ n ∈ relators n r ∧ w <:+: (List.replicate J c.toWord).flatten ∧
        ∀ next : Fin M, j ⋖ next → ∃ after : List (Fin m × Bool),
          (otherOcc ∅ next).1 = (otherOcc ∅ j).1 ++ (otherOcc ∅ j).2.1 ++ G ++ after := by
    refine ⟨(occ ∅ i).2.2, [], tail, roots ∅ i, 0, by rw [List.append_nil],
      hRight, (h.stage ∅).relator i (hactive i), List.nil_infix, ?_⟩
    intro next hnext
    obtain ⟨after, hafter⟩ := hNext next hnext
    refine ⟨after, ?_⟩
    simpa only [hwordC, hStartJ, hBodyJ, List.append_assoc] using hafter.symm
  by_cases hNext : K + 1 < M
  · let q : Fin M := ⟨K + 1, hNext⟩
    have hUniqueNext (next : Fin M) (hnext : j ⋖ next) : next = q := by
      apply Fin.ext
      have hv : j.val + 1 = next.val := by
        simpa only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq] using hnext
      change next.val = K + 1
      change K + 1 = next.val at hv
      omega
    have hqword := ((isMaximalRankOccurrence_iff n r A _ _ _).mp (hotherMax q)).2.1
    have hqEnd : C.toWord.length ≤ (otherOcc ∅ q).1.length + (otherOcc ∅ q).2.1.length := by
      by_contra hnot
      obtain ⟨q', rest, hval, _hc, _hR, _hmark, _hroot, _hlen⟩ :=
        rank_original_label_value_in_common_prefix hother h hm hn hbound hprev
          C.toWord tail [] hwordA (by rw [List.append_nil]) q (by omega)
      have hq' := q'.isLt
      change q'.val = K + 1 at hval
      omega
    obtain ⟨J, hperiod⟩ := (hother.stage ∅).fractional q (hotherActive q)
    have hrel := (hother.stage ∅).relator q (hotherActive q)
    have hlenC := congrArg List.length hwordC
    simp only [List.length_append] at hlenC
    by_cases hEarly : (otherOcc ∅ q).1.length ≤ (occ ∅ i).1.length + (occ ∅ i).2.1.length
    · apply Or.inl
      refine ⟨otherRoots ∅ q, J, hrel, ?_⟩
      have hinfix : (occ ∅ i).2.2 <:+: (otherOcc ∅ q).2.1 :=
        isInfix_of_literal_interval_containment A.toWord ((occ ∅ i).1 ++ (occ ∅ i).2.1)
          (occ ∅ i).2.2 tail (otherOcc ∅ q).1 (otherOcc ∅ q).2.1 (otherOcc ∅ q).2.2
          (by simpa only [List.append_assoc] using hfull) hqword
          (by simpa only [List.length_append] using hEarly)
          (by simp only [List.length_append]; omega)
      exact hinfix.trans hperiod.isInfix
    · apply Or.inr
      have hqPrefix : (otherOcc ∅ q).1 <+: A.toWord :=
        ⟨(otherOcc ∅ q).2.1 ++ (otherOcc ∅ q).2.2, by
          simpa only [List.append_assoc] using hqword.symm⟩
      by_cases hInside : (otherOcc ∅ q).1.length < C.toWord.length
      · let first := (occ ∅ i).1 ++ (occ ∅ i).2.1
        have hfirstPrefix : first <+: A.toWord := ⟨(occ ∅ i).2.2 ++ tail, by
          simpa only [first, List.append_assoc] using hfull.symm⟩
        obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le hfirstPrefix hqPrefix
          (by simp only [first, List.length_append]; omega)
        obtain ⟨w, hw⟩ := List.prefix_of_prefix_length_le hqPrefix hSourcePrefix (by omega)
        have hSourceRight : (occ ∅ i).2.2 = G ++ w := by
          apply List.append_cancel_left (as := first)
          calc
            _ = C.toWord := by simpa only [first, List.append_assoc] using hwordC.symm
            _ = (otherOcc ∅ q).1 ++ w := hw.symm
            _ = first ++ (G ++ w) := by rw [← hG, List.append_assoc]
        have hBodyTail : w ++ tail = (otherOcc ∅ q).2.1 ++ (otherOcc ∅ q).2.2 := by
          apply List.append_cancel_left (as := (otherOcc ∅ q).1)
          calc
            _ = ((otherOcc ∅ q).1 ++ w) ++ tail := (List.append_assoc _ _ _).symm
            _ = A.toWord := by rw [hw]; exact hwordA.symm
            _ = _ := by simpa only [List.append_assoc] using hqword
        have hwlen := congrArg List.length hw
        simp only [List.length_append] at hwlen
        have hwPrefix : w <+: (otherOcc ∅ q).2.1 :=
          List.prefix_of_prefix_length_le (List.prefix_append w tail)
            ⟨(otherOcc ∅ q).2.2, hBodyTail.symm⟩ (by omega)
        refine ⟨G, w, w ++ tail, otherRoots ∅ q, J, hSourceRight,
          by rw [hRight, hSourceRight, List.append_assoc], hrel,
          (hwPrefix.trans hperiod).isInfix, ?_⟩
        intro next hnext
        rw [hUniqueNext next hnext]
        refine ⟨[], ?_⟩
        change (otherOcc ∅ q).1 = (otherOcc ∅ j).1 ++ (otherOcc ∅ j).2.1 ++ G ++ []
        simpa only [first, hStartJ, hBodyJ, List.append_nil, List.append_assoc] using hG.symm
      · apply hEmptyGap
        intro next hnext
        rw [hUniqueNext next hnext]
        exact List.prefix_of_prefix_length_le hSourcePrefix hqPrefix (by omega)
  · apply Or.inr
    apply hEmptyGap
    intro next hnext
    have hv : j.val + 1 = next.val := by
      simpa only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq] using hnext
    change K + 1 = next.val at hv
    have := next.isLt
    omega

end

end BurnsideX.Proof
