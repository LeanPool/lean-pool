/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.TwoHeldForeignPower

/-! # A power outside every original occurrence survives every actual mask -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
  {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
  {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots words
    familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hm hn hbound hs hprev hFamily hSigned in
theorem rank_foreign_power_after_all_original_ends_retained_at_actual_cut
    (a c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s)
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (copies : ℕ) (hCopies : 1 ≤ copies) (P Q : List (Fin m × Bool))
    (hWord : A.toWord = P ++ (List.replicate copies a.toWord).flatten ++ Q)
    (hEnds : ∀ i : Fin N,
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤ P.length)
    (base : Finset (Fin N)) :
    ∃ Pnew Qnew : List (Fin m × Bool),
      (words base).toWord = Pnew ++ (List.replicate (copies - 1) a.toWord).flatten ++ Qnew ∧
      ∀ j ∈ base, (signedOcc base j).1.length ≤ Pnew.length := by
  classical
  by_cases hEmpty : base = ∅
  · subst base
    have hSplit : (List.replicate copies a.toWord).flatten =
        (List.replicate (copies - 1) a.toWord).flatten ++ a.toWord := by
      conv_lhs => rw [show copies = (copies - 1) + 1 by omega,
        List.replicate_add, List.flatten_append]
      simp only [List.replicate_one, List.flatten_singleton]
    refine ⟨P, a.toWord ++ Q, ?_, ?_⟩
    · simpa only [hFamily.source, hSplit, List.append_assoc] using hWord
    · intro j hj
      exact False.elim (Finset.notMem_empty j hj)
  have hNonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  let i := base.max' hNonempty
  have hi : i ∈ base := Finset.max'_mem _ _
  let T := base.erase i
  have hiT : i ∉ T := Finset.notMem_erase _ _
  have hEarlier (q : Fin N) (hq : q ∈ T) : q < i :=
    lt_of_le_of_ne (Finset.le_max' base q (Finset.mem_of_mem_erase hq))
      (Finset.ne_of_mem_erase hq)
  have hFace (U : Finset (Fin N)) (_hU : U ⊆ T) (q : Fin N) (hq : q ∈ T \ U)
      (_hFalse : ¬False) : (signedOcc (insert q U) i).2.2 = (signedOcc U i).2.2 :=
    ((hSigned.face U q (Finset.mem_sdiff.mp hq).2 i
      (ne_of_gt (hEarlier q (Finset.mem_sdiff.mp hq).1))).after_context
        (hEarlier q (Finset.mem_sdiff.mp hq).1)).1
  have hContext : (signedOcc T i).2.2 = (signedOcc ∅ i).2.2 := by
    simpa only [Finset.filter_false] using
      finite_subset_locality (fun _ : Fin N => False) T
        (fun U => (signedOcc U i).2.2) hFace T (Finset.Subset.refl _)
  have hOriginal := (hSigned.side ∅ i).unprocessed (Finset.notMem_empty _)
  have hMax : IsMaximalRankOccurrence n s A
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal i (by simp)
  have hMarkWord := ((isMaximalRankOccurrence_iff n s A _ _ _).mp hMax).2.1
  have hHead : (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 <+: A.toWord :=
    ⟨(familyOcc ∅ i).2.2, hMarkWord.symm⟩
  have hP : P <+: A.toWord :=
    ⟨(List.replicate copies a.toWord).flatten ++ Q,
      by simpa only [List.append_assoc] using hWord.symm⟩
  obtain ⟨before, hBefore⟩ := List.prefix_of_prefix_length_le hHead hP
    (by simpa only [List.length_append] using hEnds i)
  have hSuffix : (signedOcc T i).2.2 =
      before ++ (List.replicate copies a.toWord).flatten ++ Q := by
    rw [hContext, hOriginal.1]
    apply List.append_cancel_left (as := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1)
    simpa only [← hBefore, List.append_assoc] using hMarkWord.symm.trans hWord
  obtain ⟨Pnew, Qnew, hCut, hStart⟩ :=
    rank_foreign_power_suffix_retained_at_output_cut_after_left_face
      hm hn hbound hs hprev hFamily hSigned T i hiT a c hc hMarker
        copies hCopies before Q hSuffix
  have hCutFinal : (words base).toWord =
      Pnew ++ (List.replicate (copies - 1) a.toWord).flatten ++ Qnew := by
    simpa only [T, Finset.insert_erase hi] using hCut
  have hStartFinal : (signedOcc base i).1.length ≤ Pnew.length := by
    simpa only [T, Finset.insert_erase hi] using hStart
  refine ⟨Pnew, Qnew, hCutFinal, ?_⟩
  intro j hj
  exact ((hSigned.ordered base).monotone (Finset.le_max' base j hj)).trans hStartFinal

include hbound hs hFamily hSigned in
theorem rank_foreign_power_before_all_original_starts_retained_at_any_mask
    (a c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s)
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (copies : ℕ) (hCopies : 1 ≤ copies) (P Q : List (Fin m × Bool))
    (hWord : A.toWord = P ++ (List.replicate copies a.toWord).flatten ++ Q)
    (hStarts : ∀ i : Fin N,
      P.length + (List.replicate copies a.toWord).flatten.length ≤ (familyOcc ∅ i).1.length)
    (base : Finset (Fin N)) :
    P ++ (List.replicate (copies - 1) a.toWord).flatten <+: (words base).toWord := by
  classical
  have hPowerPrefix : P ++ (List.replicate (copies - 1) a.toWord).flatten <+:
      P ++ (List.replicate copies a.toWord).flatten :=
    (List.prefix_append_right_inj P).mpr (flatten_replicate_prefix a.toWord (Nat.sub_le copies 1))
  by_cases hEmpty : base = ∅
  · subst base
    exact hPowerPrefix.trans ⟨Q, by simpa only [hFamily.source] using hWord.symm⟩
  have hNonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  let i := base.min' hNonempty
  have hi : i ∈ base := Finset.min'_mem _ _
  let T := base.erase i
  have hiT : i ∉ T := Finset.notMem_erase _ _
  have hLater (q : Fin N) (hq : q ∈ T) : i < q :=
    lt_of_le_of_ne (Finset.min'_le base q (Finset.mem_of_mem_erase hq))
      (Finset.ne_of_mem_erase hq).symm
  have hFace (U : Finset (Fin N)) (_hU : U ⊆ T) (q : Fin N) (hq : q ∈ T \ U)
      (_hFalse : ¬False) : (signedOcc (insert q U) i).1 = (signedOcc U i).1 :=
    ((hSigned.face U q (Finset.mem_sdiff.mp hq).2 i
      (ne_of_lt (hLater q (Finset.mem_sdiff.mp hq).1))).before_context
        (hLater q (Finset.mem_sdiff.mp hq).1)).1
  have hContext : (signedOcc T i).1 = (signedOcc ∅ i).1 := by
    simpa only [Finset.filter_false] using
      finite_subset_locality (fun _ : Fin N => False) T
        (fun U => (signedOcc U i).1) hFace T (Finset.Subset.refl _)
  have hOriginal := (hSigned.side ∅ i).unprocessed (Finset.notMem_empty _)
  have hMax : IsMaximalRankOccurrence n s A
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal i (by simp)
  have hMarkWord := ((isMaximalRankOccurrence_iff n s A _ _ _).mp hMax).2.1
  have hHead : (familyOcc ∅ i).1 <+: A.toWord :=
    ⟨(familyOcc ∅ i).2.1 ++ (familyOcc ∅ i).2.2,
      by simpa only [List.append_assoc] using hMarkWord.symm⟩
  have hP : P ++ (List.replicate copies a.toWord).flatten <+: A.toWord := ⟨Q, hWord.symm⟩
  obtain ⟨after, hAfter⟩ := List.prefix_of_prefix_length_le hP hHead
    (by simpa only [List.length_append] using hStarts i)
  have hSource : (familyOcc T i).1 = P ++
      (List.replicate copies a.toWord).flatten ++ after := by
    rw [← ((hSigned.side T i).unprocessed hiT).1, hContext, hOriginal.1]
    exact hAfter.symm
  obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hDiag⟩ :=
    hSigned.processed_diagram (insert i T) i (Finset.mem_insert_self _ _)
  rw [Finset.erase_insert hiT] at hDiag
  have hAvoid : ¬a.toWord <:+: d₁.toWord := by
    intro hInfix
    exact (isPowerFreeModulo_iff n (s - 1) 15 d₁).mp (IsCanonicalTriangle.free hDiag.triangle).1 c
      (root_properties_of_pow_mem_relators n s (by omega) (by omega) c hc).1
      (relator_not_mem_earlier_of_definition n s (by omega) (by omega) (c ^ n) hc)
      (hMarker.trans hInfix)
  have hSplit : (List.replicate copies a.toWord).flatten =
      (List.replicate (copies - 1) a.toWord).flatten ++ a.toWord := by
    conv_lhs => rw [show copies = (copies - 1) + 1 by omega,
      List.replicate_add, List.flatten_append]
    simp only [List.replicate_one, List.flatten_singleton]
  have hPast : P ++ (List.replicate (copies - 1) a.toWord).flatten <+: p.toWord :=
    isPrefix_of_suffix_avoids _ (a.toWord ++ after) _ _
      (by simpa only [hSplit, List.append_assoc] using hSource.symm.trans hDiag.left)
      (fun hInfix => hAvoid ((List.prefix_append a.toWord after).isInfix.trans hInfix))
  have hResult := hPast.trans ⟨d₃.toWord ++ middle ++ tail,
    by simpa only [List.append_assoc] using hDiag.word.symm⟩
  simpa only [T, Finset.insert_erase hi] using hResult

end

end BurnsideX.Proof
