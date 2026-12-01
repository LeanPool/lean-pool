/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationOriginalWindowLabels
public import LeanPool.BurnsideX.Proof.Turns.LongPrefixMaximality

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

/-- Every source label before the last is unchanged in the ambient family.
The last keeps its exact index, START and aligned root; only a last body
touching the prefix boundary can extend. -/
theorem rank_original_last_label_of_prefix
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
        (otherOcc ∅ (Fin.castLE hKM (Fin.last K))).2.1 = (occ ∅ (Fin.last K)).2.1) := by
  classical
  let i := Fin.last K
  have hactive (q : Fin (K + 1)) : q ∈ Finset.univ \ (∅ : Finset (Fin (K + 1))) := by simp
  have hotherActive (q : Fin M) : q ∈ Finset.univ \ (∅ : Finset (Fin M)) := by simp
  have hmax (q : Fin (K + 1)) :
      IsMaximalRankOccurrence n r C (occ ∅ q).1 (occ ∅ q).2.1 (occ ∅ q).2.2 := by
    simpa only [h.source] using (h.stage ∅).maximal q (hactive q)
  have hotherMax (q : Fin M) :
      IsMaximalRankOccurrence n r A (otherOcc ∅ q).1 (otherOcc ∅ q).2.1 (otherOcc ∅ q).2.2 := by
    simpa only [hother.source] using (hother.stage ∅).maximal q (hotherActive q)
  have hwordC := ((isMaximalRankOccurrence_iff n r C _ _ _).mp (hmax i)).2.1
  have hlengthC := congrArg List.length hwordC
  simp only [List.length_append] at hlengthC
  obtain ⟨tail, hTail⟩ := hprefix
  have hwordA : A.toWord = C.toWord ++ tail := hTail.symm
  have hwordC' : C.toWord = C.toWord ++ [] := by rw [List.append_nil]
  have hBefore (q : Fin K) :
      (occ ∅ q.castSucc).1.length + (occ ∅ q.castSucc).2.1.length < C.toWord.length := by
    have hqi : q.castSucc < i := by change q.val < K; exact q.isLt
    have hend := (hmax q.castSucc).end_lt_of_start_lt C _ _ _ _ _ _ (hmax i) (h.ordered hqi)
    omega
  have finish (j : Fin M) (hvalue : j.val = K)
      (hstart : (otherOcc ∅ j).1 = (occ ∅ i).1)
      (hroot : otherRoots ∅ j = roots ∅ i)
      (hbody : (occ ∅ i).2.1 <+: (otherOcc ∅ j).2.1)
      (hend : (occ ∅ i).2.2 = [] ∨ (otherOcc ∅ j).2.1 = (occ ∅ i).2.1) :
      ∃ hKM : K + 1 ≤ M,
        (∀ q : Fin K,
          (otherOcc ∅ (Fin.castLE hKM q.castSucc)).1 = (occ ∅ q.castSucc).1 ∧
          (otherOcc ∅ (Fin.castLE hKM q.castSucc)).2.1 = (occ ∅ q.castSucc).2.1 ∧
          otherRoots ∅ (Fin.castLE hKM q.castSucc) = roots ∅ q.castSucc) ∧
        (otherOcc ∅ (Fin.castLE hKM i)).1 = (occ ∅ i).1 ∧
        otherRoots ∅ (Fin.castLE hKM i) = roots ∅ i ∧
        (occ ∅ i).2.1 <+: (otherOcc ∅ (Fin.castLE hKM i)).2.1 ∧
        ((occ ∅ i).2.2 = [] ∨
          (otherOcc ∅ (Fin.castLE hKM i)).2.1 = (occ ∅ i).2.1) := by
    have hKM : K + 1 ≤ M := by have := j.isLt; omega
    have hj : j = Fin.castLE hKM i := by apply Fin.ext; exact hvalue
    refine ⟨hKM, ?_, by simpa only [← hj] using hstart,
      by simpa only [← hj] using hroot, by simpa only [← hj] using hbody,
      by simpa only [← hj] using hend⟩
    intro q
    obtain ⟨q', rest, hq', _hc, _hR, hmark, hroot, _hlen⟩ :=
      rank_original_label_value_in_common_prefix h hother hm hn hbound hprev
        C.toWord [] tail hwordC' hwordA q.castSucc (hBefore q)
    have hq : q' = Fin.castLE hKM q.castSucc := by apply Fin.ext; exact hq'
    exact ⟨by simpa only [hq] using congrArg (fun t => t.1) hmark,
      by simpa only [hq] using congrArg (fun t => t.2.1) hmark,
      by simpa only [hq] using hroot⟩
  by_cases hR : (occ ∅ i).2.2 = []
  · have hEnd : (occ ∅ i).1.length + (occ ∅ i).2.1.length = C.toWord.length := by
      rw [hR, List.length_nil] at hlengthC
      omega
    obtain ⟨J, hperiod⟩ := (h.stage ∅).fractional i (hactive i)
    have hrel := (h.stage ∅).relator i (hactive i)
    have h78 : 78 * (roots ∅ i).toWord.length ≤ (occ ∅ i).2.1.length := by
      simpa only [(h.stage ∅).period_length i (hactive i)] using (h.original_bounds i).1
    have h16 : 16 * (roots ∅ i).toWord.length ≤ (occ ∅ i).2.1.length := by omega
    have hr : 0 < r := ((isMaximalRankOccurrence_iff n r C _ _ _).mp (hmax i)).1
    have htraceA : A.toWord = (occ ∅ i).1 ++ (occ ∅ i).2.1 ++ tail := by
      rw [hwordA, hwordC, hR]
      simp only [List.append_nil, List.append_assoc]
    obtain ⟨v, R, T, hnew, hnewPeriod, hprefixV⟩ :=
      exists_maximal_rank_occurrence_of_long_prefix m n hm hn hbound r hr hprev
        C A (occ ∅ i).1 (occ ∅ i).2.1 (occ ∅ i).2.2 (occ ∅ i).2.1 tail
        (hmax i) (roots ∅ i) hrel J hperiod (List.prefix_refl _) h16 htraceA
    obtain ⟨j, hj, _hunique⟩ := exists_unique_rank_certification_label_index (by omega) hother
      ((occ ∅ i).1, v, R) (roots ∅ i) T hnew hrel hnewPeriod
      (h78.trans hprefixV.length_le)
    have hstart : (otherOcc ∅ j).1 = (occ ∅ i).1 := congrArg (fun t => t.1) hj.1
    have hbody : (otherOcc ∅ j).2.1 = v := congrArg (fun t => t.2.1) hj.1
    have hLower : K ≤ j.val := by
      by_contra hlt
      let q : Fin K := ⟨j.val, by omega⟩
      obtain ⟨q', rest, hval, _hc, _hR, hmark, _hroot, _hlen⟩ :=
        rank_original_label_value_in_common_prefix h hother hm hn hbound hprev
          C.toWord [] tail hwordC' hwordA q.castSucc (hBefore q)
      have hqj : q' = j := by apply Fin.ext; exact hval
      have hqi : q.castSucc < i := by change q.val < K; exact q.isLt
      have hltStart := h.ordered hqi
      change (occ ∅ q.castSucc).1.length < (occ ∅ i).1.length at hltStart
      have heqStart : (occ ∅ q.castSucc).1 = (occ ∅ i).1 :=
        (congrArg (fun t => t.1) hmark).symm.trans (by simpa only [hqj] using hstart)
      rw [heqStart] at hltStart
      exact (lt_irrefl _) hltStart
    have hUpper : j.val ≤ K := by
      by_contra hgt
      let q : Fin M := ⟨K, by have := j.isLt; omega⟩
      have hqj : q < j := by change K < j.val; omega
      have hltStart := hother.ordered hqj
      change (otherOcc ∅ q).1.length < (otherOcc ∅ j).1.length at hltStart
      rw [hstart] at hltStart
      have hqInside : (otherOcc ∅ q).1.length + (otherOcc ∅ q).2.1.length < C.toWord.length := by
        by_contra hnot
        have hsame := IsMaximalRankOccurrence.eq_of_contains_long_occurrence m n hm hn hbound r
          hprev A (occ ∅ i).1 (occ ∅ i).2.1 tail htraceA (roots ∅ i) hrel J hperiod h16
          (otherOcc ∅ q).1 (otherOcc ∅ q).2.1 (otherOcc ∅ q).2.2
          (occ ∅ i).1 v R (hotherMax q) hnew (by omega) (by omega) le_rfl
          (by have := hprefixV.length_le; omega)
        have hsameLen := congrArg List.length hsame.1
        omega
      obtain ⟨q', rest, hval, _hc, _hR, hmark, _hroot, _hlen⟩ :=
        rank_original_label_value_in_common_prefix hother h hm hn hbound hprev
          C.toWord tail [] hwordA hwordC' q hqInside
      have hqi : q' = i := by apply Fin.ext; exact hval
      have heqStart : (otherOcc ∅ q).1 = (occ ∅ i).1 := by
        simpa only [hqi] using (congrArg (fun t => t.1) hmark).symm
      rw [heqStart] at hltStart
      exact (lt_irrefl _) hltStart
    exact finish j (by omega) hstart hj.2 (by simpa only [hbody] using hprefixV) (Or.inl hR)
  · have hInside : (occ ∅ i).1.length + (occ ∅ i).2.1.length < C.toWord.length := by
      have hpositive := List.length_pos_iff.mpr hR
      omega
    obtain ⟨j, rest, hvalue, _hc, _hTail, hmark, hroot, _hlen⟩ :=
      rank_original_label_value_in_common_prefix h hother hm hn hbound hprev
        C.toWord [] tail hwordC' hwordA i hInside
    have hstart := congrArg (fun t => t.1) hmark
    have hbody := congrArg (fun t => t.2.1) hmark
    exact finish j hvalue hstart hroot
      (by simpa only [hbody] using List.prefix_refl (occ ∅ i).2.1) (Or.inr hbody)

end

end BurnsideX.Proof
