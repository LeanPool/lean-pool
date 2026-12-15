/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationLabelIndex
public import LeanPool.BurnsideX.Proof.Turns.SharedWindowMaximality
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder
public import Mathlib.Order.Interval.Finset.Fin

/-! # Complete original-label correspondence inside an actual common window -/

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
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r - 1 → RankCoreHypotheses m n q triangles)

include h hother hm hn hbound hprev

/-- An eligible original mark strictly inside a literal common prefix has
an actual target label with the same START, body, aligned root and period.
The suffix remainder is constructed from the actual common prefix. -/
theorem rank_original_label_in_common_prefix
    (common oldTail newTail : List (Fin m × Bool))
    (hA : A.toWord = common ++ oldTail) (hB : B.toWord = common ++ newTail)
    (i : Fin N) (hi : (occ ∅ i).1.length + (occ ∅ i).2.1.length < common.length) :
    ∃ (j : Fin M) (tail : List (Fin m × Bool)),
      common = (occ ∅ i).1 ++ (occ ∅ i).2.1 ++ tail ∧
      (occ ∅ i).2.2 = tail ++ oldTail ∧
      otherOcc ∅ j = ((occ ∅ i).1, (occ ∅ i).2.1, tail ++ newTail) ∧
      otherRoots ∅ j = roots ∅ i ∧ otherLengths j = lengths i := by
  have hactive (q : Fin N) : q ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hmax : IsMaximalRankOccurrence n r A (occ ∅ i).1 (occ ∅ i).2.1 (occ ∅ i).2.2 := by
    simpa only [h.source] using (h.stage ∅).maximal i (hactive i)
  obtain ⟨tail, hcommon, _hne, hTail, hnew⟩ := hmax.in_common_prefix
    m n hm hn hbound r hprev A B (occ ∅ i).1 (occ ∅ i).2.1 (occ ∅ i).2.2
    common oldTail newTail hA hB hi
  obtain ⟨K, hfrac⟩ := (h.stage ∅).fractional i (hactive i)
  obtain ⟨j, hj, _hunique⟩ := exists_unique_rank_certification_label_index (by omega) hother
    ((occ ∅ i).1, (occ ∅ i).2.1, tail ++ newTail) (roots ∅ i) K
    hnew ((h.stage ∅).relator i (hactive i)) hfrac
    (by simpa only [(h.stage ∅).period_length i (hactive i)] using (h.original_bounds i).1)
  refine ⟨j, tail, hcommon, hTail, hj.1, hj.2, ?_⟩
  have hlen := (hother.stage ∅).period_length j (by simp)
  rw [hj.2, (h.stage ∅).period_length i (hactive i)] at hlen
  exact hlen.symm

/-- Completeness in BOTH directions fixes the actual original prefix label
number. In particular, matching marks form a consecutive complete window,
not merely an injection into the target enumeration. -/
theorem rank_original_label_value_in_common_prefix
    (common oldTail newTail : List (Fin m × Bool))
    (hA : A.toWord = common ++ oldTail) (hB : B.toWord = common ++ newTail)
    (i : Fin N) (hi : (occ ∅ i).1.length + (occ ∅ i).2.1.length < common.length) :
    ∃ (j : Fin M) (tail : List (Fin m × Bool)), j.val = i.val ∧
      common = (occ ∅ i).1 ++ (occ ∅ i).2.1 ++ tail ∧
      (occ ∅ i).2.2 = tail ++ oldTail ∧
      otherOcc ∅ j = ((occ ∅ i).1, (occ ∅ i).2.1, tail ++ newTail) ∧
      otherRoots ∅ j = roots ∅ i ∧ otherLengths j = lengths i := by
  classical
  obtain ⟨j, tail, hcommon, hTail, hj, hroot, hlen⟩ :=
    rank_original_label_in_common_prefix h hother hm hn hbound hprev common oldTail newTail hA hB
        i hi
  have hactive (q : Fin N) : q ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hotherActive (q : Fin M) : q ∈ Finset.univ \ (∅ : Finset (Fin M)) := by simp
  have hinside (q : Fin N) (hqi : q ≤ i) :
      (occ ∅ q).1.length + (occ ∅ q).2.1.length < common.length := by
    rcases eq_or_lt_of_le hqi with heq | hlt
    · simpa only [heq] using hi
    · have hend := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (h.stage ∅).maximal q
        (hactive q)).end_lt_of_start_lt
        (words ∅) _ _ _ _ _ _ ((h.stage ∅).maximal i (hactive i)) (h.ordered hlt)
      omega
  have hjinside : (otherOcc ∅ j).1.length + (otherOcc ∅ j).2.1.length < common.length := by
    simpa only [hj] using hi
  have hotherInside (q : Fin M) (hqj : q ≤ j) :
      (otherOcc ∅ q).1.length + (otherOcc ∅ q).2.1.length < common.length := by
    rcases eq_or_lt_of_le hqj with heq | hlt
    · simpa only [heq] using hjinside
    · have hend := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hother.stage ∅).maximal q
        (hotherActive q)).end_lt_of_start_lt
        (otherWords ∅) _ _ _ _ _ _ ((hother.stage ∅).maximal j (hotherActive j)) (hother.ordered
            hlt)
      omega
  have hforward : ∀ q ∈ Finset.Iic i, ∃ q' ∈ Finset.Iic j,
      (otherOcc ∅ q').1.length = (occ ∅ q).1.length := by
    intro q hq
    obtain ⟨q', rest, _hc, _hT, hmark, _hr, _hl⟩ := rank_original_label_in_common_prefix
      h hother hm hn hbound hprev common oldTail newTail hA hB q (hinside q (Finset.mem_Iic.mp hq))
    refine ⟨q', Finset.mem_Iic.mpr (hother.ordered.le_iff_le.mp ?_), ?_⟩
    · simpa only [hmark, hj] using h.ordered.monotone (Finset.mem_Iic.mp hq)
    · simp only [hmark]
  have hback : ∀ q' ∈ Finset.Iic j, ∃ q ∈ Finset.Iic i,
      (otherOcc ∅ q').1.length = (occ ∅ q).1.length := by
    intro q' hq'
    obtain ⟨q, rest, _hc, _hT, hmark, _hr, _hl⟩ := rank_original_label_in_common_prefix
      hother h hm hn hbound hprev common newTail oldTail hB hA q'
        (hotherInside q' (Finset.mem_Iic.mp hq'))
    refine ⟨q, Finset.mem_Iic.mpr (h.ordered.le_iff_le.mp ?_), ?_⟩
    · have ho := hother.ordered.monotone (Finset.mem_Iic.mp hq')
      simpa only [hmark, hj] using ho
    · simp only [hmark]
  choose f hf using hforward
  have hcard : (Finset.Iic i).card = (Finset.Iic j).card := by
    apply Finset.card_bij f (fun q hq => (hf q hq).1)
    · intro q hq q' hq' heq
      apply h.ordered.injective
      change (occ ∅ q).1.length = (occ ∅ q').1.length
      have hqpos := (hf q hq).2
      have hq'pos := (hf q' hq').2
      rw [heq] at hqpos
      omega
    · intro q' hq'
      obtain ⟨q, hq, hpos⟩ := hback q' hq'
      refine ⟨q, hq, hother.ordered.injective ?_⟩
      have hqpos := (hf q hq).2
      omega
  have hvalue : j.val = i.val := by
    simpa only [Fin.card_Iic, Nat.add_right_cancel_iff] using hcard.symm
  exact ⟨j, tail, hvalue, hcommon, hTail, hj, hroot, hlen⟩

end

end BurnsideX.Proof
