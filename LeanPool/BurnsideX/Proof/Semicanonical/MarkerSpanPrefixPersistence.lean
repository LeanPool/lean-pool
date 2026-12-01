/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.TwoHeldForeignPower
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerExtremePersistence

/-! # A marker span before every selected label fixes an actual output prefix -/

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
theorem rank_prefix_through_eight_foreign_periods_of_selected_labels_after_span
    (k l : Fin N) (hCover : k ⋖ l)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ t ≤ s, relators n t)) (hc : c ^ n ∈ relators n s)
    (before after : List (Fin m × Bool))
    (hGap : (familyOcc ∅ l).1 = (familyOcc ∅ k).1 ++ (familyOcc ∅ k).2.1 ++ before ++
      (List.replicate 10 a.toWord).flatten ++ (List.replicate 15 c.toWord).flatten ++ after)
    (base : Finset (Fin N)) (hSelected : ∀ j ∈ base, k < j) :
    ((familyOcc ∅ k).1 ++ (familyOcc ∅ k).2.1 ++ before) ++
      (List.replicate 8 a.toWord).flatten <+: (words base).toWord := by
  classical
  let HEAD := (familyOcc ∅ k).1 ++ (familyOcc ∅ k).2.1 ++ before
  have hActive (i : Fin N) : i ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hMax (i : Fin N) : IsMaximalRankOccurrence n s A
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal i (hActive i)
  have hMarkWord (i : Fin N) : A.toWord =
      (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ (familyOcc ∅ i).2.2 :=
    ((isMaximalRankOccurrence_iff n s A _ _ _).mp (hMax i)).2.1
  have hSourcePrefix : HEAD ++ (List.replicate 10 a.toWord).flatten ++
      (List.replicate 15 c.toWord).flatten <+: A.toWord :=
    ⟨after ++ (familyOcc ∅ l).2.1 ++ (familyOcc ∅ l).2.2,
      by simpa only [hGap, HEAD, List.append_assoc] using (hMarkWord l).symm⟩
  have hTenSplit : (List.replicate 10 a.toWord).flatten =
      (List.replicate 8 a.toWord).flatten ++ (List.replicate 2 a.toWord).flatten := by
    rw [show 10 = 8 + 2 from rfl, List.replicate_add, List.flatten_append]
  have hEightPrefix : HEAD ++ (List.replicate 8 a.toWord).flatten <+: A.toWord := by
    exact (show HEAD ++ (List.replicate 8 a.toWord).flatten <+:
      HEAD ++ (List.replicate 10 a.toWord).flatten ++ (List.replicate 15 c.toWord).flatten from
        ⟨(List.replicate 2 a.toWord).flatten ++ (List.replicate 15 c.toWord).flatten,
          by simp only [hTenSplit, List.append_assoc]⟩).trans hSourcePrefix
  by_cases hEmpty : base = ∅
  · subst base
    simpa only [hFamily.source] using hEightPrefix
  have hNonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  let j := base.min' hNonempty
  have hj : j ∈ base := Finset.min'_mem _ _
  have hMin (i : Fin N) (hi : i ∈ base) : j ≤ i := Finset.min'_le base i hi
  have hlj : l ≤ j := by
    have hC := Fin.covBy_iff.mp hCover
    have hC' := Nat.covBy_iff_add_one_eq.mp hC
    have hkj := hSelected j hj
    change k.val < j.val at hkj
    change l.val ≤ j.val
    omega
  have hJprefix : (familyOcc ∅ j).1 <+: A.toWord :=
    ⟨(familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2,
      by simpa only [List.append_assoc] using (hMarkWord j).symm⟩
  have hSpanLength : (HEAD ++ (List.replicate 10 a.toWord).flatten ++
      (List.replicate 15 c.toWord).flatten).length ≤ (familyOcc ∅ j).1.length := by
    have hL := hFamily.ordered.monotone hlj
    have hLength := congrArg List.length hGap
    simp only [HEAD, List.length_append] at hLength ⊢
    omega
  obtain ⟨tail, hSourceJ⟩ := List.prefix_of_prefix_length_le hSourcePrefix hJprefix hSpanLength
  obtain ⟨p, d₁, d₂, d₃, e, middle, outputTail, hDiag⟩ :=
    hSigned.processed_diagram {j} j (Finset.mem_singleton_self _)
  simp only [Finset.erase_singleton] at hDiag
  have hAvoid : ¬(List.replicate 15 c.toWord).flatten <:+: d₁.toWord :=
    (isPowerFreeModulo_iff n (s - 1) 15 d₁).mp (IsCanonicalTriangle.free hDiag.triangle).1 c
      (root_properties_of_pow_mem_relators n s (by omega) (by omega) c hc).1
      (relator_not_mem_earlier_of_definition n s (by omega) (by omega) (c ^ n) hc)
  have hP : HEAD ++ (List.replicate 10 a.toWord).flatten <+: p.toWord :=
    isPrefix_of_suffix_avoids _ ((List.replicate 15 c.toWord).flatten ++ tail) _ _
      (by simpa only [List.append_assoc] using hSourceJ.trans hDiag.left)
      (fun h => hAvoid ((List.prefix_append _ tail).isInfix.trans h))
  have hOutputPrefix : HEAD ++ (List.replicate 10 a.toWord).flatten <+:
      (words {j}).toWord :=
    hP.trans ⟨d₃.toWord ++ middle ++ outputTail,
      by simpa only [List.append_assoc] using hDiag.word.symm⟩
  obtain ⟨finalTail, hFinalTail⟩ := hOutputPrefix
  have hOutputWord : (words {j}).toWord = (HEAD ++ (List.replicate 8 a.toWord).flatten) ++
      (List.replicate 2 a.toWord).flatten ++ finalTail := by
    simpa only [hTenSplit, List.append_assoc] using hFinalTail.symm
  have hObserverWord := ((isMaximalRankOccurrence_iff n s (words {j}) _ _ _).mp
    hDiag.maximal).2.1
  obtain ⟨K, hFraction⟩ := hDiag.fractional
  have hEnd : (HEAD ++ (List.replicate 8 a.toWord).flatten).length +
      (List.replicate 2 a.toWord).flatten.length ≤
        (signedOcc {j} j).1.length + (signedOcc {j} j).2.1.length := by
    have hPast := hP.length_le
    have hContains := hDiag.contains_end
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hPast ⊢
    omega
  have hStart := rank_fractional_occurrence_starts_after_foreign_periodic_span
    m n hm hn hbound s hs hprev a (signedRoots {j} j) ha hcan hnot hDiag.relator
      2 K (words {j}) (HEAD ++ (List.replicate 8 a.toWord).flatten)
        (List.replicate 2 a.toWord).flatten finalTail
          (signedOcc {j} j).1 (signedOcc {j} j).2.1 (signedOcc {j} j).2.2
            hOutputWord hObserverWord (List.infix_refl _)
              (by rw [PowerRemainder.length_flatten_replicate]) hFraction hEnd
  have hInitialPrefix : HEAD ++ (List.replicate 8 a.toWord).flatten <+: (words {j}).toWord :=
    ⟨(List.replicate 2 a.toWord).flatten ++ finalTail,
      by simpa only [List.append_assoc] using hOutputWord.symm⟩
  have hObserverPrefix : (signedOcc {j} j).1 <+: (words {j}).toWord :=
    ⟨(signedOcc {j} j).2.1 ++ (signedOcc {j} j).2.2,
      by simpa only [List.append_assoc] using hObserverWord.symm⟩
  have hBeforeObserver := List.prefix_of_prefix_length_le hInitialPrefix hObserverPrefix hStart.le
  have hThroughCore : HEAD ++ (List.replicate 8 a.toWord).flatten <+:
      (signedOcc {j} j).1 ++ signedLeft {j} j ++ sideCores j true :=
    hBeforeObserver.trans ⟨signedLeft {j} j ++ sideCores j true, by simp only [List.append_assoc]⟩
  exact hSigned.prefix_of_first_processed_cut j base hj hMin _ hThroughCore

end

end BurnsideX.Proof
