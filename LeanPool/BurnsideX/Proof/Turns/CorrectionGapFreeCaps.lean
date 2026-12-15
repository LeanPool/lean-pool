/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.CorrectionGapLocality
public import LeanPool.BurnsideX.ART.Word.PowerRemainder

/-! Actual output gaps through a single correcting face. The added cap is
a fragment of the SAME outgoing side; the remaining piece is a factor of
the original full gap. No union of free pieces is asserted. -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem target_start_before_output_cap_end_of_consumed_free_gap
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (B c : FreeGroup (Fin m))
    (M z R incoming tail outputPrefix outputCap newLeft newBody : List (Fin m × Bool))
    (hc : c ^ n ∈ relators n s) (K : ℕ)
    (hz : z <+: (List.replicate K c.toWord).flatten)
    (hzlong : 15 * c.toWord.length ≤ z.length)
    (hFree : ¬(List.replicate 15 c.toWord).flatten <:+: incoming)
    (hCut : incoming ++ tail = M ++ z ++ R)
    (hOutput : B.toWord = outputPrefix ++ outputCap ++ tail)
    (hNew : IsMaximalRankOccurrence n s B newLeft newBody R)
    (hConsumed : M.length ≤ incoming.length) :
    newLeft.length ≤ outputPrefix.length + outputCap.length := by
  have hIncoming : incoming <+: M ++ z ++ R := ⟨tail, hCut⟩
  have hM : M <+: M ++ z ++ R := ⟨z ++ R, by simp only [List.append_assoc]⟩
  have hIncomingLength : incoming.length < M.length + z.length := by
    by_contra hNot
    have hzIn : z <:+: incoming := isInfix_of_literal_interval_containment
      (M ++ z ++ R) M z R [] incoming tail rfl
      (by simpa only [List.nil_append] using hCut.symm) (by simp) (by omega)
    have hMarker : (List.replicate 15 c.toWord).flatten <+: z :=
      List.prefix_of_prefix_length_le
        (flatten_replicate_prefix c.toWord (by omega : 15 ≤ K + 15))
        (hz.trans (flatten_replicate_prefix c.toWord (by omega : K ≤ K + 15)))
        (by simpa only [PowerRemainder.length_flatten_replicate] using hzlong)
    exact hFree (hMarker.isInfix.trans hzIn)
  obtain ⟨removed, hRemoved⟩ := List.prefix_of_prefix_length_le hM hIncoming hConsumed
  have hIncomingMz : incoming <+: M ++ z := List.prefix_of_prefix_length_le hIncoming
    (List.prefix_append (M ++ z) R) (by simp only [List.length_append]; omega)
  obtain ⟨retained, hRetained⟩ := hIncomingMz
  have hzSplit : z = removed ++ retained := by
    apply List.append_cancel_left (as := M)
    simpa only [← hRemoved, List.append_assoc] using hRetained.symm
  have hTail : tail = retained ++ R := by
    apply List.append_cancel_left (as := incoming)
    simpa only [← hRetained, List.append_assoc] using hCut
  have hRetainedPeriod : retained <:+: (List.replicate K c.toWord).flatten :=
    (show retained <:+ z from ⟨removed, hzSplit.symm⟩).isInfix.trans hz.isInfix
  obtain ⟨b, J, hb, _, hPeriod⟩ := exists_aligned_rank_period
    m n hm hn hbound s hs hprev c hc retained K hRetainedPeriod
  have hNewWord := ((isMaximalRankOccurrence_iff n s B newLeft newBody R).mp hNew).2.1
  have hCandidate : B.toWord = (outputPrefix ++ outputCap) ++ retained ++ R := by
    simpa only [hTail, List.append_assoc] using hOutput
  have hLength := congrArg List.length (hCandidate.symm.trans hNewWord)
  simp only [List.length_append] at hLength
  by_contra hNot
  have hMax := ((isMaximalRankOccurrence_iff n s B newLeft newBody R).mp hNew).2.2.2
    (outputPrefix ++ outputCap) retained R hCandidate ⟨b, J, hb, hPeriod⟩
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
  omega

theorem correction_right_gap_has_free_cap_and_source_suffix
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (A B c : FreeGroup (Fin m))
    (sourcePrefix M z R incoming tail outputPrefix middle outputCap
      ownLeft ownBody newLeft newBody G : List (Fin m × Bool))
    (hc : c ^ n ∈ relators n s) (K : ℕ)
    (hz : z <+: (List.replicate K c.toWord).flatten)
    (hzlong : 15 * c.toWord.length ≤ z.length)
    (hSource : IsMaximalRankOccurrence n s A (sourcePrefix ++ M) z R)
    (hIncomingFree : ¬(List.replicate 15 c.toWord).flatten <:+: incoming)
    (hOutputFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: outputCap)
    (hCut : incoming ++ tail = M ++ z ++ R)
    (hOutput : B.toWord = outputPrefix ++ middle ++ outputCap ++ tail)
    (hNew : IsMaximalRankOccurrence n s B newLeft newBody R)
    (hOwnEnd : outputPrefix.length + middle.length ≤ ownLeft.length + ownBody.length)
    (hGap : newLeft = ownLeft ++ ownBody ++ G) :
    ∃ P Z : List (Fin m × Bool), G = P ++ Z ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: P) ∧ Z <:+ M ∧ (Z ≠ [] → newBody = z) := by
  have hNewWord := ((isMaximalRankOccurrence_iff n s B newLeft newBody R).mp hNew).2.1
  have hGapWord : B.toWord = (ownLeft ++ ownBody) ++ G ++ (newBody ++ R) := by
    simpa only [hGap, List.append_assoc] using hNewWord
  by_cases hConsumed : M.length ≤ incoming.length
  · have hNewStart := target_start_before_output_cap_end_of_consumed_free_gap
      hm hn hbound hs hprev B c M z R incoming tail (outputPrefix ++ middle)
      outputCap newLeft newBody hc K hz hzlong hIncomingFree hCut
      (by simpa only [List.append_assoc] using hOutput) hNew hConsumed
    have hGapLength := congrArg List.length hGap
    simp only [List.length_append] at hGapLength hNewStart
    have hGapIn : G <:+: outputCap := isInfix_of_literal_interval_containment B.toWord
      (ownLeft ++ ownBody) G (newBody ++ R) (outputPrefix ++ middle) outputCap tail
      hGapWord (by simpa only [List.append_assoc] using hOutput)
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    exact ⟨G, [], by simp only [List.append_nil],
      fun b hb hSub => hOutputFree b hb (hSub.trans hGapIn), List.nil_suffix,
      fun h => False.elim (h rfl)⟩
  · have hIncoming : incoming <+: M ++ z ++ R := ⟨tail, hCut⟩
    have hM : M <+: M ++ z ++ R := by
      simpa only [List.append_assoc] using List.prefix_append M (z ++ R)
    obtain ⟨rest, hRest⟩ := List.prefix_of_prefix_length_le hIncoming hM (by omega)
    have hRestLength := congrArg List.length hRest
    simp only [List.length_append] at hRestLength
    have hTail : tail = rest ++ z ++ R := by
      apply List.append_cancel_left (as := incoming)
      simpa only [← hRest, List.append_assoc] using hCut
    have hSourceWord := ((isMaximalRankOccurrence_iff n s A _ _ _).mp hSource).2.1
    have hIncomingInA : incoming <:+: A.toWord := ⟨sourcePrefix, tail, by
      simpa only [hCut, List.append_assoc] using hSourceWord.symm⟩
    have hIncomingWord : (FreeGroup.mk incoming).toWord = incoming := by
      rw [FreeGroup.toWord_mk, (FreeGroup.isReduced_toWord.infix hIncomingInA).reduce_eq]
    have hBody : newBody = z := by
      by_contra hChanged
      have hExposed := gap_prefix_correction_of_changed_right_occurrence m n hm hn hbound s hprev
        A B (FreeGroup.mk incoming) sourcePrefix (outputPrefix ++ middle ++ outputCap)
        M z R tail newLeft newBody hSourceWord
        (by simpa only [List.append_assoc] using hOutput)
        (by rw [hIncomingWord]; exact hCut) hSource hNew hChanged
      have hLength := hExposed.length_le
      rw [hIncomingWord] at hLength
      omega
    have hNewLeft : newLeft = (outputPrefix ++ middle) ++ (outputCap ++ rest) := by
      apply List.append_cancel_right (bs := z ++ R)
      simpa only [hBody, hTail, List.append_assoc] using hNewWord.symm.trans hOutput
    have hGapSuffix : G <:+ outputCap ++ rest := by
      apply List.suffix_of_suffix_length_le
        (show G <:+ newLeft from ⟨ownLeft ++ ownBody, by simpa only [List.append_assoc] using
            hGap.symm⟩)
        (show outputCap ++ rest <:+ newLeft from ⟨outputPrefix ++ middle, hNewLeft.symm⟩)
      have hLength := congrArg List.length (hGap.symm.trans hNewLeft)
      simp only [List.length_append] at hLength ⊢
      omega
    have hRestSuffix : rest <:+ M := ⟨incoming, hRest⟩
    by_cases hShort : G.length ≤ rest.length
    · have hGSuffix : G <:+ rest := List.suffix_of_suffix_length_le hGapSuffix
        (List.suffix_append outputCap rest) hShort
      exact ⟨[], G, by simp only [List.nil_append],
        (fun b hb hSub => hOutputFree b hb (hSub.trans List.nil_infix)),
        hGSuffix.trans hRestSuffix, fun _ => hBody⟩
    · have hRestG : rest <:+ G := List.suffix_of_suffix_length_le
        (List.suffix_append outputCap rest) hGapSuffix (by omega)
      obtain ⟨P, hP⟩ := hRestG
      obtain ⟨head, hHead⟩ := hGapSuffix
      have hPSuffix : P <:+ outputCap := ⟨head, by
        apply List.append_cancel_right (bs := rest)
        simpa only [← hP, List.append_assoc] using hHead⟩
      exact ⟨P, rest, hP.symm,
        fun b hb hSub => hOutputFree b hb (hSub.trans hPSuffix.isInfix),
        hRestSuffix, fun _ => hBody⟩

theorem correction_right_gap_has_free_cap_and_source_factor
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (A B c : FreeGroup (Fin m))
    (sourcePrefix M z R incoming tail outputPrefix middle outputCap
      ownLeft ownBody newLeft newBody G : List (Fin m × Bool))
    (hc : c ^ n ∈ relators n s) (K : ℕ)
    (hz : z <+: (List.replicate K c.toWord).flatten)
    (hzlong : 15 * c.toWord.length ≤ z.length)
    (hSource : IsMaximalRankOccurrence n s A (sourcePrefix ++ M) z R)
    (hIncomingFree : ¬(List.replicate 15 c.toWord).flatten <:+: incoming)
    (hOutputFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: outputCap)
    (hCut : incoming ++ tail = M ++ z ++ R)
    (hOutput : B.toWord = outputPrefix ++ middle ++ outputCap ++ tail)
    (hNew : IsMaximalRankOccurrence n s B newLeft newBody R)
    (hOwnEnd : outputPrefix.length + middle.length ≤ ownLeft.length + ownBody.length)
    (hGap : newLeft = ownLeft ++ ownBody ++ G) :
    ∃ P Z : List (Fin m × Bool), G = P ++ Z ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: P) ∧ Z <:+: M := by
  obtain ⟨P, Z, hG, hP, hZ, _⟩ := correction_right_gap_has_free_cap_and_source_suffix
    hm hn hbound hs hprev A B c sourcePrefix M z R incoming tail outputPrefix middle outputCap
      ownLeft ownBody newLeft newBody G hc K hz hzlong hSource hIncomingFree hOutputFree
      hCut hOutput hNew hOwnEnd hGap
  exact ⟨P, Z, hG, hP, hZ.isInfix⟩

end BurnsideX.Proof
