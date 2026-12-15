/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import Mathlib.Order.Cover
public import LeanPool.BurnsideX.Proof.Turns.FreePeriodicMiddleCuts
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder
public import LeanPool.BurnsideX.Proof.Turns.PreservedMarkerContexts
public import Mathlib.Order.Interval.Finset.Fin

/-! # A literal middle retained while turns outside its two cores are made -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s N : ℕ} {A : FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E] {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    (h : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)

include h

end

/-- An actual factor with no strictly internal long occurrence selects at
most two processed boundary faces. The factor is never treated as a maximal
occurrence: maximality is used only for the supplied actual processed marks.
If a processed body contains the factor, its fractional body supplies the
single-middle alternative instead. Empty left or right classes retain the
nearest actual held index and its precise physical cut. -/
theorem rank_prepared_factor_held_boundary_alternative
    {m n s N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (W : FreeGroup (Fin m)) (outsideLeft v outsideRight : List (Fin m × Bool))
    (hword : W.toWord = outsideLeft ++ v ++ outsideRight)
    (T : Finset (Fin N))
    (occ : Fin N → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hOrdered : StrictMono (fun i => (occ i).1.length))
    (hMarks : ∀ i ∈ T,
      IsMaximalRankOccurrence n s W (occ i).1 (occ i).2.1 (occ i).2.2 ∧
      ∃ a : FreeGroup (Fin m), ∃ K : ℕ, a ^ n ∈ relators n s ∧
        (occ i).2.1 <+: (List.replicate K a.toWord).flatten ∧
          78 * a.toWord.length ≤ (occ i).2.1.length)
    (hsmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (FreeGroup.mk v) L u R ∧
      ∃ a : FreeGroup (Fin m), ∃ K : ℕ, a ^ n ∈ relators n s ∧
        u <+: (List.replicate K a.toWord).flatten ∧ 78 * a.toWord.length ≤ u.length)) :
    (∃ i ∈ T, v <:+: (occ i).2.1) ∨ T = ∅ ∨
      (∃ i ∈ T,
        (occ i).1.length ≤ outsideLeft.length ∧
        (occ i).1.length + (occ i).2.1.length < outsideLeft.length + v.length ∧
        ∀ k ∈ T, k ≤ i) ∨
      (∃ j ∈ T,
        outsideLeft.length < (occ j).1.length ∧
        outsideLeft.length + v.length ≤ (occ j).1.length + (occ j).2.1.length ∧
        ∀ k ∈ T, j ≤ k) ∨
      ∃ i j : Fin N, i ∈ T ∧ j ∈ T ∧ i < j ∧
        (occ i).1.length ≤ outsideLeft.length ∧
        (occ i).1.length + (occ i).2.1.length < outsideLeft.length + v.length ∧
        outsideLeft.length < (occ j).1.length ∧
        outsideLeft.length + v.length ≤ (occ j).1.length + (occ j).2.1.length ∧
        ∀ k ∈ T, k ≠ i → k ≠ j → k < i ∨ j < k := by
  classical
  by_cases hContains : ∃ i ∈ T,
      (occ i).1.length ≤ outsideLeft.length ∧
        outsideLeft.length + v.length ≤ (occ i).1.length + (occ i).2.1.length
  · obtain ⟨i, hi, hleft, hright⟩ := hContains
    have hmax := (hMarks i hi).1
    have hmarkWord := ((isMaximalRankOccurrence_iff n s W _ _ _).mp hmax).2.1
    exact Or.inl ⟨i, hi, isInfix_of_literal_interval_containment W.toWord
      outsideLeft v outsideRight (occ i).1 (occ i).2.1 (occ i).2.2
      hword hmarkWord hleft hright⟩
  apply Or.inr
  by_cases hEmpty : T = ∅
  · exact Or.inl hEmpty
  apply Or.inr
  have hReduced : FreeGroup.IsReduced v := FreeGroup.isReduced_toWord.infix
    (show v <:+: W.toWord from ⟨outsideLeft, outsideRight, hword.symm⟩)
  have hvWord : (FreeGroup.mk v).toWord = [] ++ v ++ [] := by
    rw [FreeGroup.toWord_mk, hReduced.reduce_eq]
    simp only [List.nil_append, List.append_nil]
  have hNoInternal (i : Fin N) (hi : i ∈ T) :
      ¬(outsideLeft.length < (occ i).1.length ∧
        (occ i).1.length + (occ i).2.1.length < outsideLeft.length + v.length) := by
    intro hinside
    obtain ⟨hmax, a, K, ha, hperiod, hlong⟩ := hMarks i hi
    obtain ⟨P, Q, _, hP, hQ, _, _, hmaxLocal⟩ := hmax.in_common_middle
      m n hm hn hbound s hprev W (FreeGroup.mk v)
      (occ i).1 (occ i).2.1 (occ i).2.2 outsideLeft outsideRight [] [] v
      hword hvWord hinside.1 hinside.2
    apply hsmall
    refine ⟨P, (occ i).2.1, Q, hP, hQ, ?_, a, K, ha, hperiod, hlong⟩
    simpa only [List.nil_append, List.append_nil] using hmaxLocal
  have hClass (i : Fin N) (hi : i ∈ T) :
      (occ i).1.length ≤ outsideLeft.length ∨
        outsideLeft.length + v.length ≤ (occ i).1.length + (occ i).2.1.length := by
    have hno := hNoInternal i hi
    omega
  have hLeftEnd (i : Fin N) (hi : i ∈ T) (hleft : (occ i).1.length ≤ outsideLeft.length) :
      (occ i).1.length + (occ i).2.1.length < outsideLeft.length + v.length := by
    have hno : ¬((occ i).1.length ≤ outsideLeft.length ∧
        outsideLeft.length + v.length ≤ (occ i).1.length + (occ i).2.1.length) :=
      fun h => hContains ⟨i, hi, h⟩
    omega
  have hRightStart (i : Fin N) (hi : i ∈ T)
      (hright : outsideLeft.length + v.length ≤ (occ i).1.length + (occ i).2.1.length) :
      outsideLeft.length < (occ i).1.length := by
    have hno : ¬((occ i).1.length ≤ outsideLeft.length ∧
        outsideLeft.length + v.length ≤ (occ i).1.length + (occ i).2.1.length) :=
      fun h => hContains ⟨i, hi, h⟩
    omega
  let leftLabels := T.filter (fun i => (occ i).1.length ≤ outsideLeft.length)
  let rightLabels := T.filter (fun i => outsideLeft.length + v.length ≤
    (occ i).1.length + (occ i).2.1.length)
  by_cases hLeft : leftLabels.Nonempty
  · let i := leftLabels.max' hLeft
    have hi : i ∈ T := (Finset.mem_filter.mp (Finset.max'_mem leftLabels hLeft)).1
    have hiCut : (occ i).1.length ≤ outsideLeft.length :=
      (Finset.mem_filter.mp (Finset.max'_mem leftLabels hLeft)).2
    have hiLast (k : Fin N) (hk : k ∈ T) (hcut : (occ k).1.length ≤ outsideLeft.length) : k ≤ i :=
      Finset.le_max' leftLabels k (Finset.mem_filter.mpr ⟨hk, hcut⟩)
    by_cases hRight : rightLabels.Nonempty
    · let j := rightLabels.min' hRight
      have hj : j ∈ T := (Finset.mem_filter.mp (Finset.min'_mem rightLabels hRight)).1
      have hjCut : outsideLeft.length + v.length ≤ (occ j).1.length + (occ j).2.1.length :=
        (Finset.mem_filter.mp (Finset.min'_mem rightLabels hRight)).2
      have hjFirst (k : Fin N) (hk : k ∈ T)
          (hcut : outsideLeft.length + v.length ≤ (occ k).1.length + (occ k).2.1.length) : j ≤ k :=
        Finset.min'_le rightLabels k (Finset.mem_filter.mpr ⟨hk, hcut⟩)
      have hjStart := hRightStart j hj hjCut
      have hij : i < j := hOrdered.lt_iff_lt.mp (lt_of_le_of_lt hiCut hjStart)
      apply Or.inr ∘ Or.inr
      refine ⟨i, j, hi, hj, hij, hiCut, hLeftEnd i hi hiCut, hjStart, hjCut, ?_⟩
      intro k hk hki hkj
      rcases hClass k hk with hleft | hright
      · exact Or.inl (lt_of_le_of_ne (hiLast k hk hleft) hki)
      · exact Or.inr (lt_of_le_of_ne (hjFirst k hk hright) hkj.symm)
    · apply Or.inl
      refine ⟨i, hi, hiCut, hLeftEnd i hi hiCut, ?_⟩
      intro k hk
      rcases hClass k hk with hleft | hright
      · exact hiLast k hk hleft
      · exact False.elim (hRight ⟨k, Finset.mem_filter.mpr ⟨hk, hright⟩⟩)
  · apply Or.inr ∘ Or.inl
    have hRight : rightLabels.Nonempty := by
      obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      rcases hClass k hk with hleft | hright
      · exact False.elim (hLeft ⟨k, Finset.mem_filter.mpr ⟨hk, hleft⟩⟩)
      · exact ⟨k, Finset.mem_filter.mpr ⟨hk, hright⟩⟩
    let j := rightLabels.min' hRight
    have hj : j ∈ T := (Finset.mem_filter.mp (Finset.min'_mem rightLabels hRight)).1
    have hjCut : outsideLeft.length + v.length ≤ (occ j).1.length + (occ j).2.1.length :=
      (Finset.mem_filter.mp (Finset.min'_mem rightLabels hRight)).2
    refine ⟨j, hj, hRightStart j hj hjCut, hjCut, ?_⟩
    intro k hk
    rcases hClass k hk with hleft | hright
    · exact False.elim (hLeft ⟨k, Finset.mem_filter.mpr ⟨hk, hleft⟩⟩)
    · exact Finset.min'_le rightLabels k (Finset.mem_filter.mpr ⟨hk, hright⟩)

end BurnsideX.Proof
