/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.UniqueMaximal
public import LeanPool.BurnsideX.Proof.Turns.FreeFragments

/-! # The actual source mark at coupled normalization cuts -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A rank fraction meeting the same initial middle trace can grow only
inside the two separately free OUTPUT caps. Its part in the shared middle
cannot pass the ORIGINAL source mark's endpoint, by periodic maximality.
The source word need not itself be canonical. -/
theorem normalized_rank_fraction_length_lt_source_add_thirty
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A a b leftIn rightIn leftOut rightOut : FreeGroup (Fin m))
    (u tail middle trace rest middleTail L v R before after : List (Fin m × Bool))
    (hSource : IsMaximalRankOccurrence n s A [] u tail)
    (hCutsA : A.toWord = leftIn.toWord ++ middle ++ rightIn.toWord)
    (hSourceTrace : u = leftIn.toWord ++ trace ++ rest)
    (hMiddleTrace : middle = trace ++ middleTail)
    (hLeftCut : leftOut.toWord = L ++ before)
    (hRightCut : middleTail ++ rightOut.toWord = after ++ R)
    (hBodyCut : v = before ++ trace ++ after)
    (ha : a ^ n ∈ relators n s) (hb : b ^ n ∈ relators n s) (hPeriodLength : b.toWord.length =
        a.toWord.length)
    (J K : ℕ) (hu : u <+: (List.replicate J a.toWord).flatten)
    (hv : v <+: (List.replicate K b.toWord).flatten)
    (hTraceLong : 16 * a.toWord.length ≤ trace.length)
    (hLeftFree : IsPowerFreeModulo n (s - 1) 15 leftOut)
    (hRightFree : IsPowerFreeModulo n (s - 1) 15 rightOut) :
    v.length < u.length + 30 * a.toWord.length := by
  have haNonempty : a.toWord ≠ [] := fun h =>
    (root_properties_of_pow_mem_relators n s (by omega) hs a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h)
  have hBeforeInCap : before <:+: leftOut.toWord := ⟨L, [], by
    simpa only [List.append_nil] using hLeftCut.symm⟩
  have hBeforePeriod : before <:+: (List.replicate K b.toWord).flatten :=
    (show before <+: v from ⟨trace ++ after, by simpa only [List.append_assoc] using
        hBodyCut.symm⟩).isInfix.trans hv.isInfix
  have hBeforeLength := rank_fractional_infix_length_lt_of_powerFreeModulo m n hm hn hbound s hs
      hprev
    b leftOut hb 15 K hLeftFree before hBeforeInCap hBeforePeriod
  rw [hPeriodLength] at hBeforeLength
  have hSourceWord := ((isMaximalRankOccurrence_iff n s A [] u tail).mp hSource).2.1
  have hRestWord : (trace ++ rest) ++ tail = middle ++ rightIn.toWord := by
    apply List.append_cancel_left (as := leftIn.toWord)
    simpa only [List.nil_append, hSourceTrace, List.append_assoc] using hSourceWord.symm.trans
        hCutsA
  have hCommonBound (common : List (Fin m × Bool)) (hPrefix : common <+: middle)
      (hPeriod : List.HasPeriod common a.toWord.length) : common.length ≤ (trace ++ rest).length
          := by
    by_contra hTooLong
    have hOldPrefix : trace ++ rest <+: middle ++ rightIn.toWord := ⟨tail, hRestWord⟩
    have hCommonPrefix : common <+: middle ++ rightIn.toWord := hPrefix.trans (List.prefix_append
        _ _)
    obtain ⟨extra, hExtra⟩ := List.prefix_of_prefix_length_le hOldPrefix hCommonPrefix (by omega)
    obtain ⟨remaining, hRemaining⟩ := hPrefix
    have hMax : IsMaximalRankOccurrence n s A [] (leftIn.toWord ++ (trace ++ rest)) tail := by
      simpa only [hSourceTrace, List.append_assoc] using hSource
    have hFirst : leftIn.toWord ++ (trace ++ rest) <+: (List.replicate J a.toWord).flatten := by
      simpa only [hSourceTrace, List.append_assoc] using hu
    have hSecond : List.HasPeriod ((trace ++ rest) ++ extra) a.toWord.length := by
      simpa only [hExtra] using hPeriod
    have hUnion : A.toWord = [] ++ (leftIn.toWord ++ (trace ++ rest) ++ extra) ++
        (remaining ++ rightIn.toWord) := by
      rw [hCutsA, ← hRemaining, ← hExtra]
      simp only [List.nil_append, List.append_assoc]
    have hNil := hMax.right_extension_eq_nil A [] leftIn.toWord (trace ++ rest) extra tail
      (remaining ++ rightIn.toWord) a ha haNonempty J hFirst hSecond
      (by simp only [List.length_append]; omega) hUnion
    have hSame : common = trace ++ rest := by
      simpa only [hNil, List.append_nil] using hExtra.symm
    rw [hSame] at hTooLong
    exact hTooLong le_rfl
  have hAfterPrefix : after <+: middleTail ++ rightOut.toWord := ⟨R, hRightCut.symm⟩
  have hMiddleTailPrefix : middleTail <+: middleTail ++ rightOut.toWord := List.prefix_append _ _
  by_cases hInside : after.length ≤ middleTail.length
  · obtain ⟨remaining, hRemaining⟩ := List.prefix_of_prefix_length_le hAfterPrefix
      hMiddleTailPrefix hInside
    have hCommonPrefix : trace ++ after <+: middle := by
      refine ⟨remaining, ?_⟩
      rw [hMiddleTrace, ← hRemaining]
      simp only [List.append_assoc]
    have hCommonIn : trace ++ after <:+: v := by
      exact ⟨before, [], by simpa only [List.append_nil, List.append_assoc] using hBodyCut.symm⟩
    have hCommonPeriod : List.HasPeriod (trace ++ after) a.toWord.length := by
      rw [← hPeriodLength]
      exact (hasPeriod_flatten_replicate b.toWord K).infix (hCommonIn.trans hv.isInfix)
    have hMiddleLength := hCommonBound (trace ++ after) hCommonPrefix hCommonPeriod
    have hBodyLength := congrArg List.length hBodyCut
    have hSourceLength := congrArg List.length hSourceTrace
    simp only [List.length_append] at hBodyLength hSourceLength hMiddleLength
    omega
  · obtain ⟨rightPart, hRightPart⟩ := List.prefix_of_prefix_length_le hMiddleTailPrefix
      hAfterPrefix (by omega)
    have hRightWord : rightOut.toWord = rightPart ++ R := by
      apply List.append_cancel_left (as := middleTail)
      simpa only [← hRightPart, List.append_assoc] using hRightCut
    have hBodyMiddle : v = before ++ middle ++ rightPart := by
      rw [hBodyCut, ← hRightPart, hMiddleTrace]
      simp only [List.append_assoc]
    have hRightInCap : rightPart <:+: rightOut.toWord := ⟨[], R, by
      simpa only [List.nil_append] using hRightWord.symm⟩
    have hRightInBody : rightPart <:+: v := ⟨before ++ middle, [], by
      simpa only [List.append_nil] using hBodyMiddle.symm⟩
    have hRightLength := rank_fractional_infix_length_lt_of_powerFreeModulo m n hm hn hbound s hs
        hprev
      b rightOut hb 15 K hRightFree rightPart hRightInCap (hRightInBody.trans hv.isInfix)
    rw [hPeriodLength] at hRightLength
    have hMiddleInBody : middle <:+: v := ⟨before, rightPart, hBodyMiddle.symm⟩
    have hMiddlePeriod : List.HasPeriod middle a.toWord.length := by
      rw [← hPeriodLength]
      exact (hasPeriod_flatten_replicate b.toWord K).infix (hMiddleInBody.trans hv.isInfix)
    have hMiddleLength := hCommonBound middle (List.prefix_refl _) hMiddlePeriod
    have hBodyLength := congrArg List.length hBodyMiddle
    have hSourceLength := congrArg List.length hSourceTrace
    simp only [List.length_append] at hBodyLength hSourceLength hMiddleLength
    omega

/-- Inside a fixed middle window, a periodic prefix cannot pass the actual
right endpoint of a maximal occurrence meeting that window for a full period.
The left context and the part of the occurrence before the window are retained. -/
theorem IsMaximalRankOccurrence.periodic_middle_prefix_length_le {m n s : ℕ}
    (A a : FreeGroup (Fin m))
    (L initial rest R middle cap : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n s A L (initial ++ rest) R)
    (hword : A.toWord = L ++ initial ++ middle ++ cap)
    (ha : a ^ n ∈ relators n s) (haNonempty : a.toWord ≠ []) (K : ℕ)
    (hFraction : initial ++ rest <+: (List.replicate K a.toWord).flatten)
    (hOverlap : a.toWord.length ≤ rest.length)
    (common : List (Fin m × Bool)) (hPrefix : common <+: middle)
    (hPeriod : List.HasPeriod common a.toWord.length) :
    common.length ≤ rest.length := by
  have hMaxWord := ((isMaximalRankOccurrence_iff n s A L (initial ++ rest) R).mp hmax).2.1
  have hRestWord : rest ++ R = middle ++ cap := by
    apply List.append_cancel_left (as := L ++ initial)
    simpa only [List.append_assoc] using hMaxWord.symm.trans hword
  by_contra hTooLong
  have hOldPrefix : rest <+: middle ++ cap := ⟨R, hRestWord⟩
  have hCommonPrefix : common <+: middle ++ cap := hPrefix.trans (List.prefix_append _ _)
  obtain ⟨extra, hExtra⟩ := List.prefix_of_prefix_length_le hOldPrefix hCommonPrefix (by omega)
  obtain ⟨remaining, hRemaining⟩ := hPrefix
  have hSecond : List.HasPeriod (rest ++ extra) a.toWord.length := by
    simpa only [hExtra] using hPeriod
  have hUnion : A.toWord = L ++ (initial ++ rest ++ extra) ++ (remaining ++ cap) := by
    rw [hword, ← hRemaining, ← hExtra]
    simp only [List.append_assoc]
  have hNil := hmax.right_extension_eq_nil A L initial rest extra R (remaining ++ cap)
    a ha haNonempty K hFraction hSecond hOverlap hUnion
  have hSame : common = rest := by
    simpa only [hNil, List.append_nil] using hExtra.symm
  rw [hSame] at hTooLong
  exact hTooLong le_rfl

/-- Two actual maximal occurrences crossing the beginning of the SAME middle
have the same right endpoint after clipping to that middle. Consequently the
literal remaining suffix is a common prefix of their actual right contexts.
The two roots may have different phases; their equal period lengths suffice. -/
theorem maximal_rank_occurrences_shared_middle_right_tail_eq {m n s : ℕ}
    (A B a b : FreeGroup (Fin m))
    (L₀ initial₀ rest₀ R₀ cap₀ L₁ initial₁ rest₁ R₁ cap₁ middle : List (Fin m × Bool))
    (hmax₀ : IsMaximalRankOccurrence n s A L₀ (initial₀ ++ rest₀) R₀)
    (hmax₁ : IsMaximalRankOccurrence n s B L₁ (initial₁ ++ rest₁) R₁)
    (hword₀ : A.toWord = L₀ ++ initial₀ ++ middle ++ cap₀)
    (hword₁ : B.toWord = L₁ ++ initial₁ ++ middle ++ cap₁)
    (ha : a ^ n ∈ relators n s) (hb : b ^ n ∈ relators n s)
    (haNonempty : a.toWord ≠ []) (hbNonempty : b.toWord ≠ [])
    (hPeriodLength : b.toWord.length = a.toWord.length) (J K : ℕ)
    (hFraction₀ : initial₀ ++ rest₀ <+: (List.replicate J a.toWord).flatten)
    (hFraction₁ : initial₁ ++ rest₁ <+: (List.replicate K b.toWord).flatten)
    (hOverlap₀ : a.toWord.length ≤ rest₀.length)
    (hOverlap₁ : b.toWord.length ≤ rest₁.length) :
    min rest₀.length middle.length = min rest₁.length middle.length ∧
      middle.drop rest₀.length = middle.drop rest₁.length ∧
      middle.drop rest₀.length <+: R₀ ∧ middle.drop rest₁.length <+: R₁ ∧
      R₀ = middle.drop rest₀.length ++ cap₀.drop (rest₀.length - middle.length) ∧
      R₁ = middle.drop rest₁.length ++ cap₁.drop (rest₁.length - middle.length) := by
  have hRestWord (W : FreeGroup (Fin m)) (L initial rest R cap : List (Fin m × Bool))
      (hMax : IsMaximalRankOccurrence n s W L (initial ++ rest) R)
      (hWord : W.toWord = L ++ initial ++ middle ++ cap) :
      rest ++ R = middle ++ cap := by
    have h := ((isMaximalRankOccurrence_iff n s W L (initial ++ rest) R).mp hMax).2.1
    apply List.append_cancel_left (as := L ++ initial)
    simpa only [List.append_assoc] using h.symm.trans hWord
  have hRest₀ := hRestWord A L₀ initial₀ rest₀ R₀ cap₀ hmax₀ hword₀
  have hRest₁ := hRestWord B L₁ initial₁ rest₁ R₁ cap₁ hmax₁ hword₁
  have hClippedPrefix (rest R cap : List (Fin m × Bool))
      (hRest : rest ++ R = middle ++ cap) : rest.take middle.length <+: middle :=
    List.prefix_of_prefix_length_le
      ((List.take_prefix middle.length rest).trans (show rest <+: middle ++ cap from ⟨R, hRest⟩))
      (List.prefix_append middle cap) (List.length_take_le _ _)
  have hClip₀ := hClippedPrefix rest₀ R₀ cap₀ hRest₀
  have hClip₁ := hClippedPrefix rest₁ R₁ cap₁ hRest₁
  have hClipPeriod₀ : List.HasPeriod (rest₀.take middle.length) a.toWord.length :=
    (hasPeriod_flatten_replicate a.toWord J).infix
      (((List.take_prefix middle.length rest₀).isInfix.trans List.infix_append_right).trans
          hFraction₀.isInfix)
  have hClipPeriod₁ : List.HasPeriod (rest₁.take middle.length) b.toWord.length :=
    (hasPeriod_flatten_replicate b.toWord K).infix
      (((List.take_prefix middle.length rest₁).isInfix.trans List.infix_append_right).trans
          hFraction₁.isInfix)
  have hBound₀ := hmax₀.periodic_middle_prefix_length_le A a L₀ initial₀ rest₀ R₀ middle cap₀
    hword₀ ha haNonempty J hFraction₀ hOverlap₀ (rest₁.take middle.length) hClip₁
    (by simpa only [hPeriodLength] using hClipPeriod₁)
  have hBound₁ := hmax₁.periodic_middle_prefix_length_le B b L₁ initial₁ rest₁ R₁ middle cap₁
    hword₁ hb hbNonempty K hFraction₁ hOverlap₁ (rest₀.take middle.length) hClip₀
    (by simpa only [hPeriodLength] using hClipPeriod₀)
  have hEndpoint : min rest₀.length middle.length = min rest₁.length middle.length := by
    simp only [List.length_take] at hBound₀ hBound₁
    omega
  have hTailCut (rest R cap : List (Fin m × Bool))
      (hRest : rest ++ R = middle ++ cap) :
      R = middle.drop rest.length ++ cap.drop (rest.length - middle.length) := by
    have h := congrArg (List.drop rest.length) hRest
    rw [List.drop_append_length, List.drop_append] at h
    exact h
  have hTailCut₀ := hTailCut rest₀ R₀ cap₀ hRest₀
  have hTailCut₁ := hTailCut rest₁ R₁ cap₁ hRest₁
  exact ⟨hEndpoint, List.drop_eq_drop_iff.mpr hEndpoint,
    ⟨_, hTailCut₀.symm⟩, ⟨_, hTailCut₁.symm⟩, hTailCut₀, hTailCut₁⟩

end BurnsideX.Proof
