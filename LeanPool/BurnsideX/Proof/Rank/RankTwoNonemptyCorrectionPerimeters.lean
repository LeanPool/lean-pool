/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerPreparedBaseCube
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedMiddleOutsideTurns
public import LeanPool.BurnsideX.Proof.Semicanonical.MarginalClosedPrefixProfiles
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedCanonicalPrefixChains
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedBodyGapLocality
public import LeanPool.BurnsideX.Proof.Semicanonical.ClosedPrefixWinnerDecisions

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationPrefixBoundaryTailCuts

public import LeanPool.BurnsideX.Proof.Rank.CanonicalSetInterface
public import LeanPool.BurnsideX.Proof.Rank.RankTwoCorrectionPerimeter
public import LeanPool.BurnsideX.Proof.Rank.ChosenBoundaryObserver
public import LeanPool.BurnsideX.Proof.Turns.CorrectionGapLocality

/-! # Actual rank-two window pieces before their run-count projection

The correction alternatives retain canonical inputs and the SAME selected
rank-one tuple. Choosing these positioned pieces from the actual endpoint
certification is Higher. A separator-free corridor alone gives no such cut.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem retained_constant_run_empty_before_opposite_output
    {m : ℕ} (W : FreeGroup (Fin m)) (head tail : List (Fin m × Bool))
    (c : Fin m × Bool) (K L : ℕ) (hL : 0 < L)
    (hword : W.toWord = head ++ List.replicate K c ++
      List.replicate L (c.1, !c.2) ++ tail) : K = 0 := by
  by_contra hK
  have hleftNe : List.replicate K c ≠ [] := by
    simpa only [ne_eq, List.replicate_eq_nil_iff] using hK
  have hrightNe : List.replicate L (c.1, !c.2) ≠ [] := by
    simpa only [ne_eq, List.replicate_eq_nil_iff] using (show L ≠ 0 by omega)
  have hred : FreeGroup.IsReduced (List.replicate K c ++ List.replicate L (c.1, !c.2)) := by
    apply FreeGroup.isReduced_toWord.infix
    exact ⟨head, tail, by simpa only [List.append_assoc] using hword.symm⟩
  have hlast : (List.replicate K c).getLast? = some c := by
    rw [List.getLast?_eq_some_getLast hleftNe]
    exact congrArg some (List.eq_of_mem_replicate (List.getLast_mem hleftNe))
  have hfirst : (List.replicate L (c.1, !c.2)).head? = some (c.1, !c.2) := by
    rw [List.head?_eq_some_head hrightNe]
    exact congrArg some (List.eq_of_mem_replicate (List.head_mem hrightNe))
  have hsign := (List.isChain_append.mp hred).2.2 c hlast (c.1, !c.2) hfirst rfl
  cases hbit : c.2
  · have hbad : false = true := by simpa only [hbit, Bool.not_false] using hsign
    cases hbad
  · have hbad : true = false := by simpa only [hbit, Bool.not_true] using hsign
    cases hbad

private theorem exists_actual_selected_rank_two_face_diagram
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
    (A B a : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (hA : A ∈ canonicalWords n 1) (ha : a ^ n ∈ relators n 2)
    (hmax : IsMaximalRankOccurrence n 2 A L u R)
    (K : ℕ) (hperiod : u <+: (List.replicate K a.toWord).flatten)
    (hlo : 16 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 46) * a.toWord.length)
    (hB : B = rankCanonicalForm n 1
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (root : FreeGroup (Fin m))
    (hOld : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n 2 L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
        B p d₁ d₂ d₃ e root middle tail observer a.toWord.length) :
    ∃ P Q d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ middle : List (Fin m × Bool),
      R = e₂.toWord ++ Q.toWord ∧
      RankComplementDiagramHypotheses m n 2 L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
        B P d₁ d₂ d₃ e₁ root middle (e₃.toWord ++ Q.toWord) observer a.toWord.length ∧
      16 * a.toWord.length ≤ middle.length ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
        triangles 1 H K = (p, q, X, d₁, d₂, d₃)) ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
        triangles 1 H K = (p, q, X, e₁, e₂, e₃)) := by
  have hcores : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  let V := (a ^ n)⁻¹ * FreeGroup.mk u
  obtain ⟨B', P, Q, d₁, d₂, d₃, e₁, e₂, e₃, middle, _, hB', hD, hE,
      _hshape, _, hL, hR, hraw, hword, hmiddleBudget, hDselected, hEselected⟩ :=
    exists_selected_type_two_rank_turn_of_length_bounds m n hm hn hbound 2 (by omega)
      hprev a A V ha hA L u R hmax K hperiod
      ((Nat.mul_le_mul_right a.toWord.length (by omega : 15 ≤ 16)).trans hlo)
      (hhi.trans (Nat.mul_le_mul_right _ (by omega : n - 46 ≤ n - 30))) rfl
  have htarget : B' = B := hB'.trans (by simpa only [V, mul_assoc] using hB.symm)
  rw [htarget] at hword
  have hcyc := (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) a ha).2
  have huN : u.length ≤ n * a.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46))
  obtain ⟨hVprefix, hVlength⟩ := complement_prefix_and_length a hcyc n u K hperiod huN V rfl
  have hsplit : n * a.toWord.length = (n - 46) * a.toWord.length + 46 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
  have hVlong : 46 * a.toWord.length ≤ V.toWord.length := by omega
  have hmiddleLong : 16 * a.toWord.length ≤ middle.length := by omega
  have hainv : a⁻¹ ^ n ∈ relators n 2 := by
    simpa only [inv_pow] using relators_inv_of_core n 2 (by omega) (by omega) hcores (a ^ n) ha
  have hmiddleSub : middle <:+: V.toWord := ⟨d₂.toWord, e₁.toWord, hraw.symm⟩
  obtain ⟨c, J, hc, hclen, hmiddlePeriod⟩ := exists_aligned_rank_period
    m n hm hn hbound 2 (by omega) hcores a⁻¹ hainv middle n (hmiddleSub.trans hVprefix.isInfix)
  have hclen' : c.toWord.length = a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hclen
  have hseed : B.toWord = (P.toWord ++ d₃.toWord) ++ middle ++ (e₃.toWord ++ Q.toWord) := by
    simpa only [List.append_assoc] using hword
  obtain ⟨M, w, S, b, I, hnewMax, hb, hnewPeriod, hblen, hstart, hend, _⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound 2 (by omega)
      hcores B (P.toWord ++ d₃.toWord) middle (e₃.toWord ++ Q.toWord) hseed c hc J hmiddlePeriod
      (by simpa only [hclen'] using hmiddleLong)
  have hFresh : RankComplementDiagramHypotheses m n 2 L V.toWord B P d₁ d₂ d₃ e₁ b middle
      (e₃.toWord ++ Q.toWord) (M, w, S) a.toWord.length := {
    triangle := hD
    free_right := hE.free.1
    left := hL
    raw := hraw
    word := by simpa only [List.append_assoc] using hword
    maximal := hnewMax
    relator := hb
    fractional := ⟨I, hnewPeriod⟩
    period_length := hblen.trans hclen'
    contains_start := by simpa only [List.length_append] using hstart
    contains_end := by simpa only [List.length_append] using hend }
  obtain ⟨p₀, f₁, f₂, f₃, e₀, middle₀, tail₀, hOldDiagram⟩ := hOld
  have hCanB : B ∈ canonicalWords n 1 := by
    rw [hB]
    exact rankCanonicalForm_mem (hcores 1 le_rfl) _
  obtain ⟨hsame, hrootSame⟩ := rank_complement_witness_data_eq m n hm hn hbound 2 (by omega)
    hcores a⁻¹ hainv L V.toWord n
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hVprefix)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hVlong) B hCanB
    P d₁ d₂ d₃ e₁ b p₀ f₁ f₂ f₃ e₀ root middle (e₃.toWord ++ Q.toWord) middle₀ tail₀
    (M, w, S) observer
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hFresh)
    (by simpa only [V, FreeGroup.toWord_inv, FreeGroup.invRev_length] using hOldDiagram)
  exact ⟨P, Q, d₁, d₂, d₃, e₁, e₂, e₃, middle, hR,
    by simpa only [V, hsame, hrootSame] using hFresh, hmiddleLong, hDselected, hEselected⟩

private theorem maximal_body_absorbs_retained_raw_side
    {m n r : ℕ} (B a : FreeGroup (Fin m))
    (P middle rawSide tail L body R : List (Fin m × Bool))
    (hword : B.toWord = P ++ middle ++ rawSide ++ tail)
    (hmax : IsMaximalRankOccurrence n r B L body R)
    (ha : a ^ n ∈ relators n r) (hane : a.toWord ≠ []) (K : ℕ)
    (hperiod : body <+: (List.replicate K a.toWord).flatten)
    (hrawPeriod : List.HasPeriod (middle ++ rawSide) a.toWord.length)
    (hmiddle : a.toWord.length ≤ middle.length)
    (hstart : L.length ≤ P.length)
    (hend : P.length + middle.length ≤ L.length + body.length) :
    P.length + middle.length + rawSide.length ≤ L.length + body.length := by
  by_contra hshort
  have hmaxWord := ((isMaximalRankOccurrence_iff n r B L body R).mp hmax).2.1
  have hseed : B.toWord = P ++ middle ++ (rawSide ++ tail) := by
    simpa only [List.append_assoc] using hword
  obtain ⟨leftExt, rightExt, hP, hR, hbody⟩ := exists_pieces_of_literal_interval_containment
    B.toWord P middle (rawSide ++ tail) L body R hseed hmaxWord hstart hend
  have hPlen := congrArg List.length hP
  have hbodyLen := congrArg List.length hbody
  simp only [List.length_append] at hPlen hbodyLen
  have hrightLen : rightExt.length < rawSide.length := by omega
  have hrightPrefix : rightExt <+: rawSide ++ tail := ⟨R, hR.symm⟩
  obtain ⟨rawTail, hrawTail⟩ := List.prefix_of_prefix_length_le hrightPrefix
    (List.prefix_append rawSide tail) hrightLen.le
  have hmax' : IsMaximalRankOccurrence n r B L (leftExt ++ (middle ++ rightExt)) R := by
    simpa only [hbody, List.append_assoc] using hmax
  have hfirst : leftExt ++ (middle ++ rightExt) <+: (List.replicate K a.toWord).flatten := by
    simpa only [hbody, List.append_assoc] using hperiod
  have hsecond : List.HasPeriod ((middle ++ rightExt) ++ rawTail) a.toWord.length := by
    simpa only [← hrawTail, List.append_assoc] using hrawPeriod
  have hunion : B.toWord = L ++ (leftExt ++ (middle ++ rightExt) ++ rawTail) ++ tail := by
    simpa only [hP, ← hrawTail, List.append_assoc] using hword
  have hnil := hmax'.right_extension_eq_nil B L leftExt (middle ++ rightExt) rawTail R tail
    a ha hane K hfirst hsecond (by simp only [List.length_append]; omega) hunion
  have hlen := congrArg List.length hrawTail
  simp only [hnil, List.length_append, List.length_nil, Nat.add_zero] at hlen
  omega

private theorem target_start_before_output_cap_end_of_consumed_constant_gap
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (B c : FreeGroup (Fin m))
    (M z R incoming tail outputPrefix outputCap newLeft newBody : List (Fin m × Bool))
    (hc : c ^ n ∈ relators n 2) (K : ℕ)
    (hz : z <+: (List.replicate K c.toWord).flatten)
    (hzlong : c.toWord.length ≤ z.length)
    (hconstant : ∃ letter : Fin m × Bool, ∃ count : ℕ, incoming = List.replicate count letter)
    (hcut : incoming ++ tail = M ++ z ++ R)
    (houtput : B.toWord = outputPrefix ++ outputCap ++ tail)
    (hnew : IsMaximalRankOccurrence n 2 B newLeft newBody R)
    (hconsumed : M.length ≤ incoming.length) :
    newLeft.length ≤ outputPrefix.length + outputCap.length := by
  have hincoming : incoming <+: M ++ z ++ R := ⟨tail, hcut⟩
  have hM : M <+: M ++ z ++ R := ⟨z ++ R, by simp only [List.append_assoc]⟩
  have hincomingLen : incoming.length < M.length + z.length := by
    by_contra hlong
    have hzIn : z <:+: incoming := isInfix_of_literal_interval_containment
      (M ++ z ++ R) M z R [] incoming tail rfl
      (by simpa only [List.nil_append] using hcut.symm) (by simp) (by omega)
    obtain ⟨letter, count, hrun⟩ := hconstant
    have hprop := root_properties_of_pow_mem_relators n 2 (by omega) (by omega) c hc
    have hnot := relator_not_mem_earlier_of_definition n 2 (by omega) (by omega) (c ^ n) hc
    have hshort := constant_run_overlap_lt_period c.toWord z K count letter
      (primitive_word_not_constant_of_pow_absent n 1 le_rfl c hprop.1 hnot) hz.isInfix
      (by simpa only [hrun] using hzIn)
    omega
  obtain ⟨removed, hremoved⟩ := List.prefix_of_prefix_length_le hM hincoming hconsumed
  have hincomingMz : incoming <+: M ++ z := List.prefix_of_prefix_length_le hincoming
    (List.prefix_append (M ++ z) R) (by simp only [List.length_append]; omega)
  obtain ⟨retained, hretained⟩ := hincomingMz
  have hzsplit : z = removed ++ retained := by
    apply List.append_cancel_left (as := M)
    simpa only [← hremoved, List.append_assoc] using hretained.symm
  have htail : tail = retained ++ R := by
    apply List.append_cancel_left (as := incoming)
    simpa only [← hretained, List.append_assoc] using hcut
  have hretainedPeriod : retained <:+: (List.replicate K c.toWord).flatten :=
    (show retained <:+ z from ⟨removed, hzsplit.symm⟩).isInfix.trans hz.isInfix
  obtain ⟨b, J, hb, _, hperiod⟩ := exists_aligned_rank_period
    m n hm hn hbound 2 (by omega) hprev c hc retained K hretainedPeriod
  have hnewWord := ((isMaximalRankOccurrence_iff n 2 B newLeft newBody R).mp hnew).2.1
  have hcandidate : B.toWord = (outputPrefix ++ outputCap) ++ retained ++ R := by
    simpa only [htail, List.append_assoc] using houtput
  have hlen := congrArg List.length (hcandidate.symm.trans hnewWord)
  simp only [List.length_append] at hlen
  by_cases hstart : newLeft.length ≤ outputPrefix.length + outputCap.length
  · exact hstart
  · have hmax := ((isMaximalRankOccurrence_iff n 2 B newLeft newBody R).mp hnew).2.2.2
      (outputPrefix ++ outputCap) retained R hcandidate ⟨b, J, hb, hperiod⟩
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    omega

private theorem selected_rank_two_face_preserves_constant_gap
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (A B H K p q X e₁ e₂ e₃ ownRoot targetRoot : FreeGroup (Fin m))
    (hH : H ∈ canonicalWords n 1) (hK : K ∈ canonicalWords n 1)
    (hReal : TriangleRealizes n 1 H K p q X e₁ e₂ e₃)
    (hmono₁ : ∃ c : Fin m × Bool, ∃ count : ℕ, e₁.toWord = List.replicate count c)
    (hmono₂ : ∃ c : Fin m × Bool, ∃ count : ℕ, e₂.toWord = List.replicate count c)
    (sourcePrefix M z R outputPrefix middle tail ownLeft ownBody ownRight newLeft newBody G :
      List (Fin m × Bool)) (letter : Fin m × Bool)
    (hM : M = List.replicate M.length letter)
    (hSource : IsMaximalRankOccurrence n 2 A (sourcePrefix ++ M) z R)
    (hTargetRel : targetRoot ^ n ∈ relators n 2) (J : ℕ)
    (hTargetPeriod : z <+: (List.replicate J targetRoot.toWord).flatten)
    (hTargetLong : targetRoot.toWord.length ≤ z.length)
    (hcut : e₂.toWord ++ tail = M ++ z ++ R)
    (hOutput : B.toWord = outputPrefix ++ middle ++ e₃.toWord ++ tail)
    (hOwn : IsMaximalRankOccurrence n 2 B ownLeft ownBody ownRight)
    (hOwnRel : ownRoot ^ n ∈ relators n 2) (I : ℕ)
    (hOwnPeriod : ownBody <+: (List.replicate I ownRoot.toWord).flatten)
    (hRawPeriod : List.HasPeriod (middle ++ e₁.toWord) ownRoot.toWord.length)
    (hMiddleLong : ownRoot.toWord.length ≤ middle.length)
    (hOwnStart : ownLeft.length ≤ outputPrefix.length)
    (hOwnEnd : outputPrefix.length + middle.length ≤ ownLeft.length + ownBody.length)
    (hNew : IsMaximalRankOccurrence n 2 B newLeft newBody R)
    (hGap : newLeft = ownLeft ++ ownBody ++ G) :
    ∃ c : Fin m × Bool, G = List.replicate G.length c ∧
      (G <:+: M ∨ G <:+: e₂.toWord ∨ G <:+: e₃.toWord) := by
  obtain ⟨c, k, h₁⟩ := hmono₁
  obtain ⟨d, l, h₂⟩ := hmono₂
  have hDichotomy := rankOne_realizing_triangle_constant_runs_dichotomy n hn
    H K p q X e₁ e₂ e₃ hH hK hReal c d k l h₁ h₂
  have hOwnNe : ownRoot.toWord ≠ [] := fun hz =>
    (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) ownRoot hOwnRel).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hz)
  have hNewWord := ((isMaximalRankOccurrence_iff n 2 B newLeft newBody R).mp hNew).2.1
  have hGapWord : B.toWord = (ownLeft ++ ownBody) ++ G ++ (newBody ++ R) := by
    simpa only [hGap, List.append_assoc] using hNewWord
  have hGapLen := congrArg List.length hGap
  simp only [List.length_append] at hGapLen
  have hAbsorbs (hunchanged : e₃.toWord = e₁.toWord ++ e₂.toWord) :
      outputPrefix.length + middle.length + e₁.toWord.length ≤ ownLeft.length + ownBody.length := by
    exact maximal_body_absorbs_retained_raw_side B ownRoot outputPrefix middle e₁.toWord
      (e₂.toWord ++ tail) ownLeft ownBody ownRight
      (by simpa only [hunchanged, List.append_assoc] using hOutput)
      hOwn hOwnRel hOwnNe I hOwnPeriod hRawPeriod hMiddleLong hOwnStart hOwnEnd
  by_cases hconsumed : M.length ≤ e₂.toWord.length
  · have hNewStart := target_start_before_output_cap_end_of_consumed_constant_gap hm hn hbound hprev
      B targetRoot M z R e₂.toWord tail (outputPrefix ++ middle) e₃.toWord newLeft newBody
      hTargetRel J hTargetPeriod hTargetLong ⟨d, l, h₂⟩ hcut
      (by simpa only [List.append_assoc] using hOutput) hNew hconsumed
    simp only [List.length_append] at hNewStart
    rcases hDichotomy with hunchanged | ⟨_, _, _, hchanged⟩
    · have hAbsorb := hAbsorbs hunchanged
      have hCapLen := congrArg List.length hunchanged
      simp only [List.length_append] at hCapLen
      have hWindow : B.toWord = (outputPrefix ++ middle ++ e₁.toWord) ++ e₂.toWord ++ tail := by
        simpa only [hunchanged, List.append_assoc] using hOutput
      have hSub : G <:+: e₂.toWord := isInfix_of_literal_interval_containment B.toWord
        (ownLeft ++ ownBody) G (newBody ++ R) (outputPrefix ++ middle ++ e₁.toWord) e₂.toWord tail
        hGapWord hWindow (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
      exact ⟨d, eq_replicate_of_infix_constant_run (by simpa only [h₂] using hSub), Or.inr
          (Or.inl hSub)⟩
    · have hWindow : B.toWord = (outputPrefix ++ middle) ++ e₃.toWord ++ tail := by
        simpa only [List.append_assoc] using hOutput
      have hSub : G <:+: e₃.toWord := isInfix_of_literal_interval_containment B.toWord
        (ownLeft ++ ownBody) G (newBody ++ R) (outputPrefix ++ middle) e₃.toWord tail
        hGapWord hWindow (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
      exact ⟨(c.1, !c.2), eq_replicate_of_infix_constant_run (by simpa only [hchanged] using hSub),
        Or.inr (Or.inr hSub)⟩
  · have hIncoming : e₂.toWord <+: M ++ z ++ R := ⟨tail, hcut⟩
    have hMprefix : M <+: M ++ z ++ R := ⟨z ++ R, by simp only [List.append_assoc]⟩
    obtain ⟨rest, hrest⟩ := List.prefix_of_prefix_length_le hIncoming hMprefix (by omega)
    have hrestLen := congrArg List.length hrest
    simp only [List.length_append] at hrestLen
    have hrestPositive : 0 < rest.length := by omega
    have hTail : tail = rest ++ z ++ R := by
      apply List.append_cancel_left (as := e₂.toWord)
      simpa only [← hrest, List.append_assoc] using hcut
    have hSourceWord : A.toWord = sourcePrefix ++ M ++ z ++ R :=
      ((isMaximalRankOccurrence_iff n 2 A (sourcePrefix ++ M) z R).mp hSource).2.1
    have hSameBody : newBody = z := by
      by_contra hchanged
      have hMsmall := gap_prefix_correction_of_changed_right_occurrence m n hm hn hbound 2 hprev
        A B e₂ sourcePrefix (outputPrefix ++ middle ++ e₃.toWord) M z R tail newLeft newBody
        hSourceWord (by simpa only [List.append_assoc] using hOutput) hcut hSource hNew hchanged
      have hlen := hMsmall.length_le
      omega
    have hNewLeft : newLeft = (outputPrefix ++ middle ++ e₃.toWord) ++ rest := by
      apply List.append_cancel_right (bs := z ++ R)
      simpa only [hSameBody, hTail, List.append_assoc] using hNewWord.symm.trans hOutput
    rcases hDichotomy with hunchanged | ⟨hcd, hover, hpositive, hchanged⟩
    · have hAbsorb := hAbsorbs hunchanged
      have hWindow : B.toWord = (outputPrefix ++ middle ++ e₁.toWord) ++ M ++ (z ++ R) := by
        simpa only [hunchanged, hTail, ← hrest, List.append_assoc] using hOutput
      have hNewLeftLen := congrArg List.length hNewLeft
      have hCapLen := congrArg List.length hunchanged
      simp only [List.length_append] at hNewLeftLen hCapLen
      have hSub : G <:+: M := isInfix_of_literal_interval_containment B.toWord
        (ownLeft ++ ownBody) G (newBody ++ R) (outputPrefix ++ middle ++ e₁.toWord) M (z ++ R)
        hGapWord hWindow (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
      have hConstant : G = List.replicate G.length letter :=
        eq_replicate_of_infix_constant_run (by rwa [hM] at hSub)
      exact ⟨letter, hConstant, Or.inl hSub⟩
    · have hE₁can : e₁ ∈ canonicalWords n 1 := by
        have hleft := ((triangleRealizes_iff n 1 H K p q X e₁ e₂ e₃).mp hReal).2.1
        exact canonicalWords_one_subword n hn H e₁ hH ⟨p.toWord, X.toWord, hleft.symm⟩
      have hk : k ≤ n / 2 := (canonicalWords_one_iff n hn e₁).mp hE₁can
        c.1 c.2 k (by rw [h₁])
      have hl : 0 < l := by omega
      have hdMember : d ∈ e₂.toWord := by
        rw [h₂]
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      have hdM : d ∈ M := (show e₂.toWord <+: M from ⟨rest, hrest⟩).subset hdMember
      have hdLetter : d = letter := by
        rw [hM] at hdM
        exact List.eq_of_mem_replicate hdM
      have hcLetter : c = letter := hcd.trans hdLetter
      have hRestSub : rest <:+: M := ⟨e₂.toWord, [], by simpa only [List.append_nil] using hrest⟩
      have hRestWord : rest = List.replicate rest.length letter :=
        eq_replicate_of_infix_constant_run (by rwa [hM] at hRestSub)
      have hOppositeWord : B.toWord = (outputPrefix ++ middle) ++
          List.replicate (n - k - l) (letter.1, !letter.2) ++
          List.replicate rest.length letter ++ (z ++ R) := by
        have hOutput' := hOutput
        rw [hchanged, hcLetter, hTail, hRestWord] at hOutput'
        simpa only [List.append_assoc] using hOutput'
      have hzero := retained_constant_run_empty_before_opposite_output B (outputPrefix ++ middle)
        (z ++ R) (letter.1, !letter.2) (n - k - l) rest.length hrestPositive
        (by simpa only [Bool.not_not, List.append_assoc] using hOppositeWord)
      omega

private theorem periodic_continuation_prefix_of_length_le
    {α : Type*} (base X Y : List α) (period : ℕ)
    (hp : 0 < period) (hbase : period ≤ base.length)
    (hX : List.HasPeriod (base ++ X) period) (hY : List.HasPeriod (base ++ Y) period)
    (hlen : X.length ≤ Y.length) : X <+: Y := by
  have hreverse := isSuffix_of_hasPeriod_common_suffix X.reverse Y.reverse base.reverse period
    hp (by simpa only [List.length_reverse] using hbase)
    (by simpa only [List.reverse_append] using hasPeriod_reverse (base ++ X) period hX)
    (by simpa only [List.reverse_append] using hasPeriod_reverse (base ++ Y) period hY)
    (by simpa only [List.length_reverse] using hlen)
  obtain ⟨before, hbefore⟩ := hreverse
  exact ⟨before.reverse, by
    simpa only [List.reverse_append, List.reverse_reverse] using congrArg List.reverse hbefore⟩

private theorem periodic_continuation_eq_nil_at_reduced_inverse_seam
    {m : ℕ} (base u R extension : List (Fin m × Bool)) (period : ℕ)
    (hp : 0 < period) (hbase : period ≤ base.length) (hu : u ≠ [])
    (hsource : FreeGroup.IsReduced (u ++ R))
    (hphase : List.HasPeriod (base ++ FreeGroup.invRev u) period)
    (hextension : List.HasPeriod (base ++ extension) period)
    (hcontext : extension <+: R) : extension = [] := by
  by_contra hne
  let x := extension.take 1
  have hxLen : x.length = 1 := by
    simp only [x, List.length_take]
    exact min_eq_left (List.length_pos_iff.mpr hne)
  have hxNe : x ≠ [] := by intro hz; rw [hz, List.length_nil] at hxLen; omega
  have hxExt : x <+: extension := List.take_prefix 1 extension
  have hxR : x <+: R := hxExt.trans hcontext
  have hxPeriod : List.HasPeriod (base ++ x) period := by
    apply hextension.infix
    exact ⟨[], extension.drop 1, by simp only [List.nil_append, x, List.append_assoc,
      List.take_append_drop]⟩
  have hxInv : x <+: FreeGroup.invRev u := periodic_continuation_prefix_of_length_le
    base x (FreeGroup.invRev u) period hp hbase hxPeriod hphase
      (by rw [hxLen, FreeGroup.invRev_length]; exact List.length_pos_iff.mpr hu)
  have hxReduced : FreeGroup.IsReduced x := hsource.right_of_append.infix hxR.isInfix
  have hxInvReduced := isReduced_invRev_of_isReduced x hxReduced
  let a := FreeGroup.mk (FreeGroup.invRev x)
  have haWord : a.toWord = FreeGroup.invRev x := by
    rw [show a = FreeGroup.mk (FreeGroup.invRev x) from rfl, FreeGroup.toWord_mk,
      hxInvReduced.reduce_eq]
  have haNe : a ≠ 1 := by
    intro haOne
    have hzero := congrArg List.length (haWord.symm.trans (by rw [haOne, FreeGroup.toWord_one]))
    simp only [FreeGroup.invRev_length, List.length_nil, hxLen] at hzero
    omega
  have haSuffix : a.toWord <:+ u := by
    rw [haWord]
    simpa only [FreeGroup.invRev_invRev] using invRev_isPrefix hxInv
  have hno := not_isReduced_append_inv_of_common_suffix a u u hu haNe (List.suffix_refl _) haSuffix
  apply hno
  have hcancelWord : a⁻¹.toWord = x := by
    rw [FreeGroup.toWord_inv, haWord, FreeGroup.invRev_invRev]
  rw [hcancelWord]
  obtain ⟨rest, hrest⟩ := hxR
  apply hsource.infix
  exact ⟨[], rest, by
    simpa only [List.nil_append, List.append_assoc] using (congrArg (fun w => u ++ w) hrest)⟩

private theorem periodic_continuation_eq_nil_before_opposite_constant_cap
    {m : ℕ} (base raw cap extension tail : List (Fin m × Bool)) (period : ℕ)
    (hp : 0 < period) (hbase : period ≤ base.length)
    (hraw : List.HasPeriod (base ++ raw) period)
    (hextension : List.HasPeriod (base ++ extension) period)
    (hcontext : extension <+: cap ++ tail)
    (c : Fin m × Bool) (K L : ℕ) (hK : 0 < K) (hL : 0 < L)
    (hRawWord : raw = List.replicate K c)
    (hCapWord : cap = List.replicate L (c.1, !c.2)) : extension = [] := by
  by_contra hne
  let x := extension.take 1
  have hxLen : x.length = 1 := by
    simp only [x, List.length_take]
    exact min_eq_left (List.length_pos_iff.mpr hne)
  have hxNe : x ≠ [] := by intro hz; rw [hz, List.length_nil] at hxLen; omega
  have hxExt : x <+: extension := List.take_prefix 1 extension
  have hxPeriod : List.HasPeriod (base ++ x) period := by
    apply hextension.infix
    exact ⟨[], extension.drop 1, by simp only [List.nil_append, x, List.append_assoc,
      List.take_append_drop]⟩
  have hxRaw : x <+: raw := periodic_continuation_prefix_of_length_le base x raw period
    hp hbase hxPeriod hraw (by rw [hxLen, hRawWord, List.length_replicate]; omega)
  have hxCap : x <+: cap := List.prefix_of_prefix_length_le (hxExt.trans hcontext)
    (List.prefix_append cap tail) (by rw [hxLen, hCapWord, List.length_replicate]; omega)
  obtain ⟨letter, hletter⟩ := List.exists_mem_of_ne_nil x hxNe
  have hRawLetter := hxRaw.subset hletter
  have hCapLetter := hxCap.subset hletter
  rw [hRawWord] at hRawLetter
  rw [hCapWord] at hCapLetter
  have hsame := (List.eq_of_mem_replicate hRawLetter).symm.trans (List.eq_of_mem_replicate
      hCapLetter)
  have hsign := congrArg Prod.snd hsame
  cases hbit : c.2
  · have hcontra : false = true := by simpa only [hbit, Bool.not_false] using hsign
    cases hcontra
  · have hcontra : true = false := by simpa only [hbit, Bool.not_true] using hsign
    cases hcontra

private theorem selected_rank_two_face_complement_right_endpoint
    {m n : ℕ} (hn : Odd n) (hbound : 491 ≤ n)
    (A B a V H K p q X e₁ e₂ e₃ root : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n 2)
    (hH : H ∈ canonicalWords n 1) (hK : K ∈ canonicalWords n 1)
    (hReal : TriangleRealizes n 1 H K p q X e₁ e₂ e₃)
    (c d : Fin m × Bool) (S T : ℕ)
    (h₁ : e₁.toWord = List.replicate S c) (h₂ : e₂.toWord = List.replicate T d)
    (sourcePrefix u Q removedLeft outputPrefix middle ownLeft ownBody ownRight : List
        (Fin m × Bool))
    (hsource : A.toWord = sourcePrefix ++ u ++ e₂.toWord ++ Q)
    (hu : u <+: (List.replicate n a.toWord).flatten) (hUne : u ≠ [])
    (hV : V = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hraw : V.toWord = removedLeft ++ middle ++ e₁.toWord)
    (houtput : B.toWord = outputPrefix ++ middle ++ e₃.toWord ++ Q)
    (hmiddle : a.toWord.length ≤ middle.length)
    (hOwn : IsMaximalRankOccurrence n 2 B ownLeft ownBody ownRight)
    (hOwnRel : root ^ n ∈ relators n 2) (I : ℕ)
    (hOwnPeriod : ownBody <+: (List.replicate I root.toWord).flatten)
    (hRootLength : root.toWord.length = a.toWord.length)
    (hstart : ownLeft.length ≤ outputPrefix.length)
    (hend : outputPrefix.length + middle.length ≤ ownLeft.length + ownBody.length) :
    (e₃.toWord = e₁.toWord ++ e₂.toWord ∧
      ownLeft.length + ownBody.length = outputPrefix.length + middle.length + e₁.toWord.length) ∨
    (c = d ∧ n / 2 < S + T ∧ 0 < n - S - T ∧
      e₃.toWord = List.replicate (n - S - T) (c.1, !c.2) ∧
      ownLeft.length + ownBody.length = outputPrefix.length + middle.length) := by
  have hcyc := (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) a ha).2
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun hz =>
    (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hz))
  obtain ⟨w, hw, hVword⟩ := exists_complement_suffix a hcyc n u hu V hV
  have hfull : V.toWord ++ FreeGroup.invRev u = (List.replicate n (a⁻¹).toWord).flatten := by
    simpa only [hVword, FreeGroup.invRev_append, invRev_flatten_replicate,
      ← FreeGroup.toWord_inv] using congrArg FreeGroup.invRev hw
  have hphaseFull : List.HasPeriod (V.toWord ++ FreeGroup.invRev u) a.toWord.length := by
    rw [hfull]
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using
      hasPeriod_flatten_replicate (a⁻¹).toWord n
  have hphase : List.HasPeriod ((middle ++ e₁.toWord) ++ FreeGroup.invRev u) a.toWord.length := by
    apply hphaseFull.infix
    exact ⟨removedLeft, [], by simp only [hraw, List.append_assoc, List.append_nil]⟩
  have hrawPeriod : List.HasPeriod (middle ++ e₁.toWord) a.toWord.length := by
    apply hphase.infix
    exact ⟨[], FreeGroup.invRev u, by simp only [List.nil_append]⟩
  have hOwnWord := ((isMaximalRankOccurrence_iff n 2 B ownLeft ownBody ownRight).mp hOwn).2.1
  obtain ⟨leftExt, rightExt, hPrefix, hRight, hBody⟩ :=
      exists_pieces_of_literal_interval_containment
    B.toWord outputPrefix middle (e₃.toWord ++ Q) ownLeft ownBody ownRight
    (by simpa only [List.append_assoc] using houtput) hOwnWord hstart hend
  have hPrefixLen := congrArg List.length hPrefix
  have hBodyLen := congrArg List.length hBody
  simp only [List.length_append] at hPrefixLen hBodyLen
  have hcontext : rightExt <+: e₃.toWord ++ Q := ⟨ownRight, hRight.symm⟩
  have hOwnHasPeriod : List.HasPeriod ownBody a.toWord.length := by
    rw [← hRootLength]
    exact (hasPeriod_flatten_replicate root.toWord I).infix hOwnPeriod.isInfix
  have hRightPeriod : List.HasPeriod (middle ++ rightExt) a.toWord.length := by
    apply hOwnHasPeriod.infix
    exact ⟨leftExt, [], by simp only [hBody, List.append_assoc, List.append_nil]⟩
  rcases rankOne_realizing_triangle_constant_runs_dichotomy n hn H K p q X e₁ e₂ e₃
      hH hK hReal c d S T h₁ h₂ with hunchanged | ⟨hcd, hover, hpositive, hchanged⟩
  · have hAbsorb := maximal_body_absorbs_retained_raw_side B root outputPrefix middle e₁.toWord
      (e₂.toWord ++ Q) ownLeft ownBody ownRight
      (by simpa only [hunchanged, List.append_assoc] using houtput) hOwn hOwnRel
      (by intro hz; rw [hz, List.length_nil] at hRootLength; omega) I hOwnPeriod
      (by simpa only [hRootLength] using hrawPeriod)
      (by simpa only [hRootLength] using hmiddle) hstart hend
    have hRightPrefix : rightExt <+: e₁.toWord ++ (e₂.toWord ++ Q) := by
      simpa only [hunchanged, List.append_assoc] using hcontext
    obtain ⟨external, hExternal⟩ := List.prefix_of_prefix_length_le
      (List.prefix_append e₁.toWord (e₂.toWord ++ Q)) hRightPrefix (by omega)
    have hExternalContext : external <+: e₂.toWord ++ Q := ⟨ownRight, by
      apply List.append_cancel_left (as := e₁.toWord)
      simpa only [← hExternal, hunchanged, List.append_assoc] using hRight.symm⟩
    have hExternalPeriod : List.HasPeriod ((middle ++ e₁.toWord) ++ external) a.toWord.length := by
      simpa only [← hExternal, List.append_assoc] using hRightPeriod
    have hsourceReduced : FreeGroup.IsReduced (u ++ (e₂.toWord ++ Q)) := by
      apply FreeGroup.isReduced_toWord.infix
      exact ⟨sourcePrefix, [], by simpa only [List.append_assoc, List.append_nil] using
          hsource.symm⟩
    have hExternalNil := periodic_continuation_eq_nil_at_reduced_inverse_seam
      (middle ++ e₁.toWord) u (e₂.toWord ++ Q) external a.toWord.length hapos
      (by simp only [List.length_append]; omega) hUne hsourceReduced hphase hExternalPeriod
          hExternalContext
    have hRightEq : rightExt = e₁.toWord := by
      simpa only [hExternalNil, List.append_nil] using hExternal.symm
    exact Or.inl ⟨hunchanged, by rw [hRightEq] at hBodyLen; omega⟩
  · have hRightInput := ((triangleRealizes_iff n 1 H K p q X e₁ e₂ e₃).mp hReal).2.2.1
    have hE₂can : e₂ ∈ canonicalWords n 1 :=
      canonicalWords_one_subword n hn K e₂ hK ⟨X⁻¹.toWord, q.toWord, hRightInput.symm⟩
    have hT : T ≤ n / 2 := (canonicalWords_one_iff n hn e₂).mp hE₂can d.1 d.2 T (by rw [h₂])
    have hRightNil := periodic_continuation_eq_nil_before_opposite_constant_cap
      middle e₁.toWord e₃.toWord rightExt Q a.toWord.length hapos hmiddle hrawPeriod hRightPeriod
      hcontext c S (n - S - T) (by omega) hpositive h₁ hchanged
    exact Or.inr ⟨hcd, hover, hpositive, hchanged, by
      rw [hRightNil, List.length_nil] at hBodyLen
      omega⟩

private theorem selected_rank_two_face_recovers_constant_source_gap
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (A B H K p q X e₁ e₂ e₃ : FreeGroup (Fin m))
    (hH : H ∈ canonicalWords n 1)
    (hReal : TriangleRealizes n 1 H K p q X e₁ e₂ e₃)
    (c d : Fin m × Bool) (S T : ℕ)
    (h₁ : e₁.toWord = List.replicate S c) (h₂ : e₂.toWord = List.replicate T d)
    (sourcePrefix M z R outputPrefix middle tail ownLeft ownBody newLeft newBody G : List
        (Fin m × Bool))
    (hSource : IsMaximalRankOccurrence n 2 A (sourcePrefix ++ M) z R)
    (hcut : e₂.toWord ++ tail = M ++ z ++ R)
    (houtput : B.toWord = outputPrefix ++ middle ++ e₃.toWord ++ tail)
    (hNew : IsMaximalRankOccurrence n 2 B newLeft newBody R)
    (hGap : newLeft = ownLeft ++ ownBody ++ G)
    (letter : Fin m × Bool) (hG : G = List.replicate G.length letter)
    (hEndpoint :
      (e₃.toWord = e₁.toWord ++ e₂.toWord ∧
        ownLeft.length + ownBody.length = outputPrefix.length + middle.length + e₁.toWord.length) ∨
      (c = d ∧ n / 2 < S + T ∧ 0 < n - S - T ∧
        e₃.toWord = List.replicate (n - S - T) (c.1, !c.2) ∧
        ownLeft.length + ownBody.length = outputPrefix.length + middle.length)) :
    ∃ sourceLetter : Fin m × Bool, M = List.replicate M.length sourceLetter ∧
      (M <:+: e₂.toWord ∨ M <:+: G) := by
  have hIncoming : e₂.toWord <+: M ++ z ++ R := ⟨tail, hcut⟩
  have hMprefix : M <+: M ++ z ++ R := ⟨z ++ R, by simp only [List.append_assoc]⟩
  by_cases hconsumed : M.length ≤ e₂.toWord.length
  · have hSub : M <+: e₂.toWord := List.prefix_of_prefix_length_le hMprefix hIncoming hconsumed
    refine ⟨d, eq_replicate_of_infix_constant_run (K := T) ?_, Or.inl hSub.isInfix⟩
    simpa only [h₂] using hSub.isInfix
  · obtain ⟨rest, hrest⟩ := List.prefix_of_prefix_length_le hIncoming hMprefix (by omega)
    have hrestLen := congrArg List.length hrest
    simp only [List.length_append] at hrestLen
    have hRestPositive : 0 < rest.length := by omega
    have hTail : tail = rest ++ z ++ R := by
      apply List.append_cancel_left (as := e₂.toWord)
      simpa only [← hrest, List.append_assoc] using hcut
    have hSourceWord : A.toWord = sourcePrefix ++ M ++ z ++ R :=
      ((isMaximalRankOccurrence_iff n 2 A (sourcePrefix ++ M) z R).mp hSource).2.1
    have hSameBody : newBody = z := by
      by_contra hchanged
      have hMsmall := gap_prefix_correction_of_changed_right_occurrence m n hm hn hbound 2 hprev
        A B e₂ sourcePrefix (outputPrefix ++ middle ++ e₃.toWord) M z R tail newLeft newBody
        hSourceWord (by simpa only [List.append_assoc] using houtput) hcut hSource hNew hchanged
      have hlen := hMsmall.length_le
      omega
    have hNewLeft : newLeft = (outputPrefix ++ middle ++ e₃.toWord) ++ rest := by
      apply List.append_cancel_right (bs := z ++ R)
      have hNewWord := ((isMaximalRankOccurrence_iff n 2 B newLeft newBody R).mp hNew).2.1
      simpa only [hSameBody, hTail, List.append_assoc] using hNewWord.symm.trans houtput
    have hGapLen := congrArg List.length hGap
    have hNewLeftLen := congrArg List.length hNewLeft
    simp only [List.length_append] at hGapLen hNewLeftLen
    have hGsuffix : G <:+ newLeft := ⟨ownLeft ++ ownBody, by
      simpa only [List.append_assoc] using hGap.symm⟩
    rcases hEndpoint with ⟨hunchanged, hend⟩ | ⟨hcd, hover, hpositive, hchanged, hend⟩
    · have hCapLen := congrArg List.length hunchanged
      simp only [List.length_append] at hCapLen
      have hMGlen : G.length = M.length := by omega
      have hMsuffix : M <:+ newLeft := ⟨outputPrefix ++ middle ++ e₁.toWord, by
        simpa only [hunchanged, ← hrest, List.append_assoc] using hNewLeft.symm⟩
      have hGM : G = M := (List.suffix_of_suffix_length_le hGsuffix hMsuffix
          hMGlen.le).eq_of_length hMGlen
      refine ⟨letter, ?_, Or.inr (by simpa only [hGM] using List.infix_refl G)⟩
      simpa only [hGM] using hG
    · have hWholeGap : G = e₃.toWord ++ rest := by
        have hlen : G.length = (e₃.toWord ++ rest).length := by
          simp only [List.length_append]
          omega
        have hWholeSuffix : e₃.toWord ++ rest <:+ newLeft := ⟨outputPrefix ++ middle, by
          simpa only [List.append_assoc] using hNewLeft.symm⟩
        exact (List.suffix_of_suffix_length_le hGsuffix hWholeSuffix hlen.le).eq_of_length hlen
      have hLetterIn : (c.1, !c.2) ∈ e₃.toWord := by
        rw [hchanged]
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      have hLetterG : (c.1, !c.2) ∈ G := by
        rw [hWholeGap]
        exact List.mem_append_left _ hLetterIn
      have hletter : (c.1, !c.2) = letter := by
        rw [hG] at hLetterG
        exact List.eq_of_mem_replicate hLetterG
      have hRestIn : rest <:+: G := by
        rw [hWholeGap]
        exact List.infix_append_right
      have hRestWord : rest = List.replicate rest.length (c.1, !c.2) := by
        have hRestRun := eq_replicate_of_infix_constant_run (show rest <:+: List.replicate
            G.length letter by
          rwa [hG] at hRestIn)
        simpa only [← hletter] using hRestRun
      have hLeftInput := ((triangleRealizes_iff n 1 H K p q X e₁ e₂ e₃).mp hReal).2.1
      have hE₁can : e₁ ∈ canonicalWords n 1 :=
        canonicalWords_one_subword n hn H e₁ hH ⟨p.toWord, X.toWord, hLeftInput.symm⟩
      have hS : S ≤ n / 2 := (canonicalWords_one_iff n hn e₁).mp hE₁can c.1 c.2 S (by rw [h₁])
      have hSourceOpposite : A.toWord = sourcePrefix ++ List.replicate T c ++
          List.replicate rest.length (c.1, !c.2) ++ (z ++ R) := by
        rw [← hrest, h₂, ← hcd, hRestWord] at hSourceWord
        simpa only [List.append_assoc] using hSourceWord
      have hzero := retained_constant_run_empty_before_opposite_output A sourcePrefix (z ++ R)
        c T rest.length hRestPositive hSourceOpposite
      omega

private theorem selected_rank_two_face_preserves_nonconstant_gap
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (A B H K p q X e₁ e₂ e₃ : FreeGroup (Fin m))
    (hH : H ∈ canonicalWords n 1)
    (hReal : TriangleRealizes n 1 H K p q X e₁ e₂ e₃)
    (c d : Fin m × Bool) (S T : ℕ)
    (h₁ : e₁.toWord = List.replicate S c) (h₂ : e₂.toWord = List.replicate T d)
    (sourcePrefix M z R outputPrefix middle tail ownLeft ownBody ownRight newLeft newBody : List
        (Fin m × Bool))
    (hSource : IsMaximalRankOccurrence n 2 A (sourcePrefix ++ M) z R)
    (hcut : e₂.toWord ++ tail = M ++ z ++ R)
    (houtput : B.toWord = outputPrefix ++ middle ++ e₃.toWord ++ tail)
    (hOwn : IsMaximalRankOccurrence n 2 B ownLeft ownBody ownRight)
    (hNew : IsMaximalRankOccurrence n 2 B newLeft newBody R)
    (hNonconstant : ¬∃ letter : Fin m × Bool, M = List.replicate M.length letter)
    (hEndpoint :
      (e₃.toWord = e₁.toWord ++ e₂.toWord ∧
        ownLeft.length + ownBody.length = outputPrefix.length + middle.length + e₁.toWord.length) ∨
      (c = d ∧ n / 2 < S + T ∧ 0 < n - S - T ∧
        e₃.toWord = List.replicate (n - S - T) (c.1, !c.2) ∧
        ownLeft.length + ownBody.length = outputPrefix.length + middle.length)) :
    newBody = z ∧ ∃ G : List (Fin m × Bool), newLeft = ownLeft ++ ownBody ++ G ∧
      ¬∃ letter : Fin m × Bool, G = List.replicate G.length letter := by
  have hIncoming : e₂.toWord <+: M ++ z ++ R := ⟨tail, hcut⟩
  have hMprefix : M <+: M ++ z ++ R := ⟨z ++ R, by simp only [List.append_assoc]⟩
  have hshort : e₂.toWord.length < M.length := by
    by_contra hnot
    have hSub : M <+: e₂.toWord := List.prefix_of_prefix_length_le hMprefix hIncoming (by omega)
    apply hNonconstant
    refine ⟨d, eq_replicate_of_infix_constant_run (K := T) ?_⟩
    simpa only [h₂] using hSub.isInfix
  obtain ⟨rest, hrest⟩ := List.prefix_of_prefix_length_le hIncoming hMprefix hshort.le
  have hrestLen := congrArg List.length hrest
  simp only [List.length_append] at hrestLen
  have hTail : tail = rest ++ z ++ R := by
    apply List.append_cancel_left (as := e₂.toWord)
    simpa only [← hrest, List.append_assoc] using hcut
  have hSourceWord : A.toWord = sourcePrefix ++ M ++ z ++ R :=
    ((isMaximalRankOccurrence_iff n 2 A (sourcePrefix ++ M) z R).mp hSource).2.1
  have hSameBody : newBody = z := by
    by_contra hchanged
    have hMsmall := gap_prefix_correction_of_changed_right_occurrence m n hm hn hbound 2 hprev
      A B e₂ sourcePrefix (outputPrefix ++ middle ++ e₃.toWord) M z R tail newLeft newBody
      hSourceWord (by simpa only [List.append_assoc] using houtput) hcut hSource hNew hchanged
    have hlen := hMsmall.length_le
    omega
  have hNewWord := ((isMaximalRankOccurrence_iff n 2 B newLeft newBody R).mp hNew).2.1
  have hNewLeft : newLeft = (outputPrefix ++ middle ++ e₃.toWord) ++ rest := by
    apply List.append_cancel_right (bs := z ++ R)
    simpa only [hSameBody, hTail, List.append_assoc] using hNewWord.symm.trans houtput
  have hEndBound : ownLeft.length + ownBody.length ≤ outputPrefix.length + middle.length +
      e₃.toWord.length := by
    rcases hEndpoint with ⟨hunchanged, hend⟩ | ⟨_, _, _, _, hend⟩
    · have hlen := congrArg List.length hunchanged
      simp only [List.length_append] at hlen
      omega
    · omega
  have hOwnWord := ((isMaximalRankOccurrence_iff n 2 B ownLeft ownBody ownRight).mp hOwn).2.1
  have hOwnPrefix : ownLeft ++ ownBody <+: B.toWord := ⟨ownRight, hOwnWord.symm⟩
  have hNewPrefix : newLeft <+: B.toWord := ⟨newBody ++ R, by
    simpa only [List.append_assoc] using hNewWord.symm⟩
  have hNewLen := congrArg List.length hNewLeft
  simp only [List.length_append] at hNewLen
  obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le hOwnPrefix hNewPrefix
    (by simp only [List.length_append]; omega)
  have hGap : newLeft = ownLeft ++ ownBody ++ G := by
    simpa only [List.append_assoc] using hG.symm
  refine ⟨hSameBody, G, hGap, ?_⟩
  rintro ⟨letter, hConstant⟩
  obtain ⟨sourceLetter, hSourceConstant, _⟩ := selected_rank_two_face_recovers_constant_source_gap
    hm hn hbound hprev A B H K p q X e₁ e₂ e₃ hH hReal c d S T h₁ h₂
    sourcePrefix M z R outputPrefix middle tail ownLeft ownBody newLeft newBody G
    hSource hcut houtput hNew hGap letter hConstant hEndpoint
  exact hNonconstant ⟨sourceLetter, hSourceConstant⟩

private theorem selected_rank_two_face_preserves_long_constant_gap
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (A B H K p q X e₁ e₂ e₃ : FreeGroup (Fin m))
    (hH : H ∈ canonicalWords n 1) (hK : K ∈ canonicalWords n 1)
    (hReal : TriangleRealizes n 1 H K p q X e₁ e₂ e₃)
    (c d : Fin m × Bool) (S T : ℕ)
    (h₁ : e₁.toWord = List.replicate S c) (h₂ : e₂.toWord = List.replicate T d)
    (sourcePrefix M z R outputPrefix middle tail ownLeft ownBody ownRight newLeft newBody : List
        (Fin m × Bool))
    (hSource : IsMaximalRankOccurrence n 2 A (sourcePrefix ++ M) z R)
    (hcut : e₂.toWord ++ tail = M ++ z ++ R)
    (houtput : B.toWord = outputPrefix ++ middle ++ e₃.toWord ++ tail)
    (hOwn : IsMaximalRankOccurrence n 2 B ownLeft ownBody ownRight)
    (hNew : IsMaximalRankOccurrence n 2 B newLeft newBody R)
    (letter : Fin m × Bool) (hM : M = List.replicate M.length letter) (hLong : n / 2 < M.length)
    (hEndpoint :
      (e₃.toWord = e₁.toWord ++ e₂.toWord ∧
        ownLeft.length + ownBody.length = outputPrefix.length + middle.length + e₁.toWord.length) ∨
      (c = d ∧ n / 2 < S + T ∧ 0 < n - S - T ∧
        e₃.toWord = List.replicate (n - S - T) (c.1, !c.2) ∧
        ownLeft.length + ownBody.length = outputPrefix.length + middle.length)) :
    newBody = z ∧ newLeft = ownLeft ++ ownBody ++ M := by
  obtain ⟨_, hLeftInput, hRightInput, _, _⟩ :=
    (triangleRealizes_iff n 1 H K p q X e₁ e₂ e₃).mp hReal
  have hE₁can : e₁ ∈ canonicalWords n 1 :=
    canonicalWords_one_subword n hn H e₁ hH ⟨p.toWord, X.toWord, hLeftInput.symm⟩
  have hE₂can : e₂ ∈ canonicalWords n 1 :=
    canonicalWords_one_subword n hn K e₂ hK ⟨X⁻¹.toWord, q.toWord, hRightInput.symm⟩
  have hS : S ≤ n / 2 := (canonicalWords_one_iff n hn e₁).mp hE₁can c.1 c.2 S (by rw [h₁])
  have hT : T ≤ n / 2 := (canonicalWords_one_iff n hn e₂).mp hE₂can d.1 d.2 T (by rw [h₂])
  have hshort : e₂.toWord.length < M.length := by rw [h₂, List.length_replicate]; omega
  have hIncoming : e₂.toWord <+: M ++ z ++ R := ⟨tail, hcut⟩
  have hMprefix : M <+: M ++ z ++ R := ⟨z ++ R, by simp only [List.append_assoc]⟩
  obtain ⟨rest, hrest⟩ := List.prefix_of_prefix_length_le hIncoming hMprefix hshort.le
  have hrestLen := congrArg List.length hrest
  simp only [List.length_append] at hrestLen
  have hRestPositive : 0 < rest.length := by omega
  have hTail : tail = rest ++ z ++ R := by
    apply List.append_cancel_left (as := e₂.toWord)
    simpa only [← hrest, List.append_assoc] using hcut
  have hSourceWord : A.toWord = sourcePrefix ++ M ++ z ++ R :=
    ((isMaximalRankOccurrence_iff n 2 A (sourcePrefix ++ M) z R).mp hSource).2.1
  have hSameBody : newBody = z := by
    by_contra hchanged
    have hMsmall := gap_prefix_correction_of_changed_right_occurrence m n hm hn hbound 2 hprev
      A B e₂ sourcePrefix (outputPrefix ++ middle ++ e₃.toWord) M z R tail newLeft newBody
      hSourceWord (by simpa only [List.append_assoc] using houtput) hcut hSource hNew hchanged
    have hlen := hMsmall.length_le
    omega
  have hNewWord := ((isMaximalRankOccurrence_iff n 2 B newLeft newBody R).mp hNew).2.1
  have hNewLeft : newLeft = (outputPrefix ++ middle ++ e₃.toWord) ++ rest := by
    apply List.append_cancel_right (bs := z ++ R)
    simpa only [hSameBody, hTail, List.append_assoc] using hNewWord.symm.trans houtput
  rcases hEndpoint with ⟨hunchanged, hend⟩ | ⟨hcd, hover, hpositive, hchanged, _hend⟩
  · have hOwnWord := ((isMaximalRankOccurrence_iff n 2 B ownLeft ownBody ownRight).mp hOwn).2.1
    have hOwnPrefix : ownLeft ++ ownBody <+: B.toWord := ⟨ownRight, hOwnWord.symm⟩
    have hRawWindow : B.toWord = (outputPrefix ++ middle ++ e₁.toWord) ++ M ++ (z ++ R) := by
      simpa only [hunchanged, hTail, ← hrest, List.append_assoc] using houtput
    have hRawPrefix : outputPrefix ++ middle ++ e₁.toWord <+: B.toWord :=
      ⟨M ++ z ++ R, by simpa only [List.append_assoc] using hRawWindow.symm⟩
    have hPrefixLen : (ownLeft ++ ownBody).length = (outputPrefix ++ middle ++ e₁.toWord).length
        := by
      simpa only [List.length_append] using hend
    have hPrefixEq := (List.prefix_of_prefix_length_le hOwnPrefix hRawPrefix
        hPrefixLen.le).eq_of_length hPrefixLen
    refine ⟨hSameBody, ?_⟩
    rw [hPrefixEq]
    simpa only [hunchanged, ← hrest, List.append_assoc] using hNewLeft
  · have hTpositive : 0 < T := by omega
    have hdM : d ∈ M := (show e₂.toWord <+: M from ⟨rest, hrest⟩).subset (by
      rw [h₂]; exact List.mem_replicate.mpr ⟨by omega, rfl⟩)
    have hdLetter : d = letter := by rw [hM] at hdM; exact List.eq_of_mem_replicate hdM
    have hcLetter : c = letter := hcd.trans hdLetter
    have hRestSub : rest <:+: M := ⟨e₂.toWord, [], by simpa only [List.append_nil] using hrest⟩
    have hRestWord : rest = List.replicate rest.length letter :=
      eq_replicate_of_infix_constant_run (by rwa [hM] at hRestSub)
    have hOppositeWord : B.toWord = (outputPrefix ++ middle) ++
        List.replicate (n - S - T) (letter.1, !letter.2) ++
        List.replicate rest.length letter ++ (z ++ R) := by
      have houtput' := houtput
      rw [hchanged, hcLetter, hTail, hRestWord] at houtput'
      simpa only [List.append_assoc] using houtput'
    have hzero := retained_constant_run_empty_before_opposite_output B (outputPrefix ++ middle)
      (z ++ R) (letter.1, !letter.2) (n - S - T) rest.length hRestPositive
      (by simpa only [Bool.not_not, List.append_assoc] using hOppositeWord)
    omega

private theorem actual_rank_two_signed_face_preserves_nonbalanced_gap
    {m n N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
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
    (hCert : RankCertificationFamilyHypotheses m n 2 N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n 2 N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hij : i < j)
    (M : List (Fin m × Bool))
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M)
    (hNonbalanced : ¬∃ letter : Fin m × Bool, M = List.replicate M.length letter ∧ M.length ≤
        n / 2) :
    (signedOcc (insert i T) j).2.1 = (signedOcc T j).2.1 ∧
      ∃ G : List (Fin m × Bool),
        (signedOcc (insert i T) j).1 =
          (signedOcc (insert i T) i).1 ++ (signedOcc (insert i T) i).2.1 ++ G ∧
        ¬∃ letter : Fin m × Bool, G = List.replicate G.length letter ∧ G.length ≤ n / 2 := by
  classical
  have hcores : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  have hiActive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
  have hStage := hCert.stage T
  have hUnprocessed := (hSigned.side T i).unprocessed hi
  have hGap' : (signedOcc T j).1 = (familyOcc T i).1 ++ (familyOcc T i).2.1 ++ M := by
    simpa only [hUnprocessed.1] using hGap
  obtain ⟨K, hperiod⟩ := hStage.fractional i hiActive
  have hlow := hStage.sixteen_periods hiActive
  have hhigh := hStage.upper_le_n_sub_fortysix hiActive
  have hOld := hSigned.processed_diagram (insert i T) i (Finset.mem_insert_self i T)
  have hOld' : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n 2 (familyOcc T i).1
        ((familyRoots T i ^ n)⁻¹ * FreeGroup.mk (familyOcc T i).2.1).toWord
        (words (insert i T)) p d₁ d₂ d₃ e (signedRoots (insert i T) i) middle tail
        (signedOcc (insert i T) i) (familyRoots T i).toWord.length := by
    simpa only [Finset.erase_insert hi, hStage.period_length i hiActive]
      using hOld
  obtain ⟨P, Q, d₁, d₂, d₃, e₁, e₂, e₃, middle, hR, hFresh, hMiddleLong, _, hESelected⟩ :=
    exists_actual_selected_rank_two_face_diagram hm hn hbound hprev (words T) (words (insert i T))
      (familyRoots T i) (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2
      hStage.canonical (hStage.relator i hiActive) (hStage.maximal i hiActive) K hperiod hlow hhigh
      (hCert.face T i hiActive).2.1 (signedOcc (insert i T) i) (signedRoots (insert i T) i) hOld'
  obtain ⟨H, J, p, q, X, hH, hJ, hTuple⟩ := hESelected
  have hReal := ((hprev 1 le_rfl).triangle H hH J hJ).1
  rw [hTuple] at hReal
  have hShape := rankOne_selected_correction_shape (by omega : 0 < m) hn
    (hprev 1 le_rfl) H J p q X e₁ e₂ e₃ hH hJ hTuple
  obtain ⟨c, S, h₁⟩ := hShape.left
  obtain ⟨d, U, h₂⟩ := hShape.right
  have hSourceOwn := ((isMaximalRankOccurrence_iff n 2 (words T)
    (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2).mp (hStage.maximal i hiActive)).2.1
  have hSourceTarget := ((isMaximalRankOccurrence_iff n 2 (words T)
    (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2).mp (hSigned.side T j).maximal).2.1
  have hContext : (familyOcc T i).2.2 = M ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
    apply List.append_cancel_left (as := (familyOcc T i).1 ++ (familyOcc T i).2.1)
    simpa only [hGap', List.append_assoc] using hSourceOwn.symm.trans hSourceTarget
  have hSourceForEndpoint : (words T).toWord = (familyOcc T i).1 ++ (familyOcc T i).2.1 ++
      e₂.toWord ++ Q.toWord := by
    simpa only [hR, List.append_assoc] using hSourceOwn
  have hOutput : (words (insert i T)).toWord = (P.toWord ++ d₃.toWord) ++ middle ++ e₃.toWord ++
      Q.toWord := by
    simpa only [List.append_assoc] using hFresh.word
  have hapos : 0 < (familyRoots T i).toWord.length := List.length_pos_iff.mpr (fun hz =>
    (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) (familyRoots T i)
      (hStage.relator i hiActive)).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have huNe : (familyOcc T i).2.1 ≠ [] := by
    intro hz
    rw [hz, List.length_nil] at hlow
    omega
  have huFull : (familyOcc T i).2.1 <+: (List.replicate n (familyRoots T i).toWord).flatten :=
    prefix_replicate_of_prefix_length_le (familyRoots T i).toWord (familyOcc T i).2.1 K n hperiod
      (hhigh.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46)))
  obtain ⟨I, hOwnPeriod⟩ := hFresh.fractional
  have hEndpoint := selected_rank_two_face_complement_right_endpoint hn hbound
    (words T) (words (insert i T)) (familyRoots T i)
    ((familyRoots T i ^ n)⁻¹ * FreeGroup.mk (familyOcc T i).2.1)
    H J p q X e₁ e₂ e₃ (signedRoots (insert i T) i) (hStage.relator i hiActive) hH hJ hReal c d S
        U h₁ h₂
    (familyOcc T i).1 (familyOcc T i).2.1 Q.toWord d₂.toWord (P.toWord ++ d₃.toWord) middle
    (signedOcc (insert i T) i).1 (signedOcc (insert i T) i).2.1 (signedOcc (insert i T) i).2.2
    hSourceForEndpoint huFull huNe rfl hFresh.raw hOutput
    (by omega) hFresh.maximal hFresh.relator I hOwnPeriod hFresh.period_length
    (by simpa only [List.length_append] using hFresh.contains_start)
    (by simpa only [List.length_append] using hFresh.contains_end)
  have hTargetSource : IsMaximalRankOccurrence n 2 (words T)
      (((familyOcc T i).1 ++ (familyOcc T i).2.1) ++ M) (signedOcc T j).2.1 (signedOcc T
          j).2.2 := by
    simpa only [hGap', List.append_assoc] using (hSigned.side T j).maximal
  have hRight := ((hSigned.face T i hi j (ne_of_gt hij)).after_context hij).1
  have hTargetNew : IsMaximalRankOccurrence n 2 (words (insert i T))
      (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1 (signedOcc T j).2.2 := by
    simpa only [hRight] using (hSigned.side (insert i T) j).maximal
  by_cases hMono : ∃ letter : Fin m × Bool, M = List.replicate M.length letter
  · obtain ⟨letter, hM⟩ := hMono
    have hLong : n / 2 < M.length := by
      by_contra hnot
      exact hNonbalanced ⟨letter, hM, by omega⟩
    have hResult := selected_rank_two_face_preserves_long_constant_gap hm hn hbound hcores
      (words T) (words (insert i T)) H J p q X e₁ e₂ e₃ hH hJ hReal c d S U h₁ h₂
      ((familyOcc T i).1 ++ (familyOcc T i).2.1) M (signedOcc T j).2.1 (signedOcc T j).2.2
      (P.toWord ++ d₃.toWord) middle Q.toWord
      (signedOcc (insert i T) i).1 (signedOcc (insert i T) i).2.1 (signedOcc (insert i T) i).2.2
      (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1
      hTargetSource (hR.symm.trans hContext) hOutput hFresh.maximal hTargetNew letter hM hLong
          hEndpoint
    exact ⟨hResult.1, M, hResult.2, hNonbalanced⟩
  · obtain ⟨hBody, G, hG, hNonconstant⟩ := selected_rank_two_face_preserves_nonconstant_gap hm hn
      hbound hcores
      (words T) (words (insert i T)) H J p q X e₁ e₂ e₃ hH hReal c d S U h₁ h₂
      ((familyOcc T i).1 ++ (familyOcc T i).2.1) M (signedOcc T j).2.1 (signedOcc T j).2.2
      (P.toWord ++ d₃.toWord) middle Q.toWord
      (signedOcc (insert i T) i).1 (signedOcc (insert i T) i).2.1 (signedOcc (insert i T) i).2.2
      (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1
      hTargetSource (hR.symm.trans hContext) hOutput hFresh.maximal hTargetNew hMono hEndpoint
    exact ⟨hBody, G, hG, fun ⟨letter, hconstant, _⟩ => hNonconstant ⟨letter, hconstant⟩⟩

private theorem actual_rank_two_signed_face_preserves_nonbalanced_gap_left
    {m n N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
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
    (hCert : RankCertificationFamilyHypotheses m n 2 N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n 2 N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (i j : Fin N) (hj : j ∉ T) (hij : i < j)
    (M : List (Fin m × Bool))
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M)
    (hNonbalanced : ¬∃ letter : Fin m × Bool, M = List.replicate M.length letter ∧ M.length ≤
        n / 2) :
    (signedOcc (insert j T) i).2.1 = (signedOcc T i).2.1 ∧
      ∃ G : List (Fin m × Bool),
        (signedOcc (insert j T) j).1 =
          (signedOcc (insert j T) i).1 ++ (signedOcc (insert j T) i).2.1 ++ G ∧
        ¬∃ letter : Fin m × Bool, G = List.replicate G.length letter ∧ G.length ≤ n / 2 := by
  classical
  have hcores : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  have hCertInv := rank_certification_family_inv hm hn hbound (by omega : 0 < 2) hcores hCert
  have hSignedInv := rank_certification_signed_family_inv hm hn hbound (by omega : 0 < 2) hcores
      hCert hSigned
  have hMirror (U : Finset (Fin N)) : (U.image Fin.rev).image Fin.rev = U := by
    rw [Finset.image_image]
    simp only [Function.comp_def, Fin.rev_rev, Finset.image_id']
  have hjInv : j.rev ∉ T.image Fin.rev := by
    intro hmem
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hmem
    have heq : k = j := Fin.rev_injective hkj
    exact hj (heq ▸ hk)
  have hWordI := ((isMaximalRankOccurrence_iff n 2 (words T)
    (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2).mp (hSigned.side T i).maximal).2.1
  have hWordJ := ((isMaximalRankOccurrence_iff n 2 (words T)
    (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2).mp (hSigned.side T j).maximal).2.1
  have hContext : (signedOcc T i).2.2 = M ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
    apply List.append_cancel_left (as := (signedOcc T i).1 ++ (signedOcc T i).2.1)
    simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
  have hGapInv : FreeGroup.invRev (signedOcc T i).2.2 =
      FreeGroup.invRev (signedOcc T j).2.2 ++ FreeGroup.invRev (signedOcc T j).2.1 ++
          FreeGroup.invRev M := by
    simpa only [FreeGroup.invRev_append, List.append_assoc] using congrArg FreeGroup.invRev hContext
  have hNonbalancedInv : ¬∃ letter : Fin m × Bool,
      FreeGroup.invRev M = List.replicate (FreeGroup.invRev M).length letter ∧
        (FreeGroup.invRev M).length ≤ n / 2 := by
    rintro ⟨letter, hconstant, hlength⟩
    apply hNonbalanced
    refine ⟨(letter.1, !letter.2), ?_, by simpa only [FreeGroup.invRev_length] using hlength⟩
    have hconstantInv := congrArg FreeGroup.invRev hconstant
    rw [FreeGroup.invRev_invRev, FreeGroup.invRev_length] at hconstantInv
    simpa only [FreeGroup.invRev, List.map_replicate, List.reverse_replicate] using hconstantInv
  have hInv := actual_rank_two_signed_face_preserves_nonbalanced_gap hm hn hbound hprev
    hCertInv hSignedInv (T.image Fin.rev) j.rev i.rev hjInv (Fin.rev_lt_rev.mpr hij)
        (FreeGroup.invRev M)
    (by simpa only [hMirror, Fin.rev_rev] using hGapInv) hNonbalancedInv
  dsimp only at hInv
  simp only [Finset.image_insert, hMirror, Fin.rev_rev] at hInv
  obtain ⟨hBodyInv, G, hNewGapInv, hNewNonbalancedInv⟩ := hInv
  have hBody : (signedOcc (insert j T) i).2.1 = (signedOcc T i).2.1 := by
    simpa only [FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hBodyInv
  have hNewContext : (signedOcc (insert j T) i).2.2 =
      FreeGroup.invRev G ++ (signedOcc (insert j T) j).2.1 ++ (signedOcc (insert j T) j).2.2 := by
    simpa only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc] using
      congrArg FreeGroup.invRev hNewGapInv
  refine ⟨hBody, FreeGroup.invRev G, ?_, ?_⟩
  · have hNewWordI := ((isMaximalRankOccurrence_iff n 2 (words (insert j T))
      (signedOcc (insert j T) i).1 (signedOcc (insert j T) i).2.1 (signedOcc (insert j T) i).2.2).mp
        (hSigned.side (insert j T) i).maximal).2.1
    have hNewWordJ := ((isMaximalRankOccurrence_iff n 2 (words (insert j T))
      (signedOcc (insert j T) j).1 (signedOcc (insert j T) j).2.1 (signedOcc (insert j T) j).2.2).mp
        (hSigned.side (insert j T) j).maximal).2.1
    apply List.append_cancel_right (bs := (signedOcc (insert j T) j).2.1 ++ (signedOcc (insert j
        T) j).2.2)
    simpa only [hNewContext, List.append_assoc] using hNewWordJ.symm.trans hNewWordI
  · rintro ⟨letter, hconstant, hlength⟩
    apply hNewNonbalancedInv
    refine ⟨(letter.1, !letter.2), ?_, by simpa only [FreeGroup.invRev_length] using hlength⟩
    have hconstantInv := congrArg FreeGroup.invRev hconstant
    rw [FreeGroup.invRev_invRev, FreeGroup.invRev_length] at hconstantInv
    simpa only [FreeGroup.invRev, List.map_replicate, List.reverse_replicate] using hconstantInv

private theorem exists_selected_rank_one_outgoing_containing_constant_word
    {m n : ℕ} (hn : Odd n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hCore : RankCoreHypotheses m n 1 triangles)
    (B : List (Fin m × Bool)) (c : Fin m × Bool) (k : ℕ)
    (hB : B = List.replicate k c) (hk : k ≤ n / 2) :
    ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
      H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
      triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧ B <:+: d₃.toWord := by
  have hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n 1 :=
    canonicalWords_one_of_constant_word n hn 1 c 0 rfl (Nat.zero_le _)
  by_cases hkZero : k = 0
  · generalize hTuple : triangles 1 1 1 = tuple
    obtain ⟨p, q, X, d₁, d₂, d₃⟩ := tuple
    exact ⟨1, 1, p, q, X, d₁, d₂, d₃, hOne, hOne, hTuple, by
      simpa only [hB, hkZero, List.replicate_zero] using (List.nil_infix : [] <:+: d₃.toWord)⟩
  have hReduced (letter : Fin m × Bool) (count : ℕ) :
      FreeGroup.IsReduced (List.replicate count letter) := by
    have hSingleton : FreeGroup.IsCyclicallyReduced
        [letter] := FreeGroup.IsCyclicallyReduced.singleton
    simpa only [List.flatten_replicate_singleton] using (hSingleton.flatten_replicate
        count).isReduced
  have hWord (letter : Fin m × Bool) (count : ℕ) :
      (FreeGroup.mk (List.replicate count letter)).toWord = List.replicate count letter := by
    rw [FreeGroup.toWord_mk, (hReduced letter count).reduce_eq]
  let h := n / 2
  let t := n - k - h
  let H := FreeGroup.mk (List.replicate h (c.1, !c.2))
  let K := FreeGroup.mk (List.replicate t (c.1, !c.2))
  let F := FreeGroup.mk (List.replicate k c)
  have hHalf := Nat.two_mul_div_two_add_one_of_odd hn
  have ht : t ≤ n / 2 := by dsimp only [t, h]; omega
  have hsum : h + t + k = n := by dsimp only [t, h]; omega
  have hHWord : H.toWord = List.replicate h (c.1, !c.2) := hWord _ _
  have hKWord : K.toWord = List.replicate t (c.1, !c.2) := hWord _ _
  have hFWord : F.toWord = List.replicate k c := hWord _ _
  have hH : H ∈ canonicalWords n 1 :=
    canonicalWords_one_of_constant_word n hn H _ h hHWord le_rfl
  have hK : K ∈ canonicalWords n 1 :=
    canonicalWords_one_of_constant_word n hn K _ t hKWord ht
  have hF : F ∈ canonicalWords n 1 :=
    canonicalWords_one_of_constant_word n hn F c k hFWord hk
  have hQuotient := RankOneSeamBounds.rankOne_quotient_raw_complementary_seam
    n [] [] (c.1, !c.2) h t k hsum
  have hQuotient' : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) (H * K) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) F := by
    simpa only [List.nil_append, List.append_nil, Bool.not_not, Prod.mk.eta,
      ← hHWord, ← hKWord, ← hFWord, ← FreeGroup.mul_mk, FreeGroup.mk_toWord] using hQuotient
  have hNormal := (rankOne_classify n hn (H * K) F).mpr hQuotient'
  rw [rankOne_fixed n hn F hF] at hNormal
  have hReal := (hCore.triangle H hH K hK).1
  generalize hTuple : triangles 1 H K = tuple at hReal
  obtain ⟨p, q, X, d₁, d₂, d₃⟩ := tuple
  obtain ⟨_, hLeft, hRight, _, hOutput⟩ :=
    (triangleRealizes_iff n 1 H K p q X d₁ d₂ d₃).mp hReal
  rw [hNormal] at hOutput
  have hOppositeInfix {word : List (Fin m × Bool)} {s t : ℕ}
      (hPositive : word <:+: List.replicate s c)
      (hNegative : word <:+: List.replicate t (c.1, !c.2)) : word = [] := by
    by_contra hne
    obtain ⟨letter, hletter⟩ := List.exists_mem_of_ne_nil word hne
    have hpos := List.eq_of_mem_replicate (hPositive.subset hletter)
    have hneg := List.eq_of_mem_replicate (hNegative.subset hletter)
    have hsign := congrArg Prod.snd (hpos.symm.trans hneg)
    cases hbit : c.2
    · have hcontra : false = true := by simpa only [hbit, Bool.not_false] using hsign
      cases hcontra
    · have hcontra : true = false := by simpa only [hbit, Bool.not_true] using hsign
      cases hcontra
  have hp : p.toWord = [] := hOppositeInfix (s := k) (t := h)
    (by rw [← hFWord]; exact ⟨[], d₃.toWord ++ q.toWord, by simpa only [List.nil_append,
        List.append_assoc] using hOutput.symm⟩)
    (by rw [← hHWord]; exact ⟨[], d₁.toWord ++ X.toWord, by simpa only [List.nil_append,
        List.append_assoc] using hLeft.symm⟩)
  have hq : q.toWord = [] := hOppositeInfix (s := k) (t := t)
    (by rw [← hFWord]; exact ⟨p.toWord ++ d₃.toWord, [], by simpa only [List.append_nil] using
        hOutput.symm⟩)
    (by rw [← hKWord]; exact ⟨X⁻¹.toWord ++ d₂.toWord, [], by simpa only [List.append_nil] using
        hRight.symm⟩)
  rw [hp, hq, List.nil_append, List.append_nil] at hOutput
  have hOutgoing : B = d₃.toWord := hB.trans (hFWord.symm.trans hOutput)
  exact ⟨H, K, p, q, X, d₁, d₂, d₃, hH, hK, hTuple,
    by simpa only [hOutgoing] using List.infix_refl d₃.toWord⟩

private theorem signed_cap_lengths_eq_of_unchanged_other_body
    {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hne : j ≠ i)
    (hBody : (signedOcc (insert i T) j).2.1 = (signedOcc T j).2.1) :
    (signedLeft T j).length = (signedLeft (insert i T) j).length ∧
      (signedRight T j).length = (signedRight (insert i T) j).length := by
  have hFace := hSigned.face T i hi j hne
  have hBefore := congrArg List.length (hSigned.core_decomposition T j)
  have hAfter := congrArg List.length (hSigned.core_decomposition (insert i T) j)
  have hBodyLen := congrArg List.length hBody
  simp only [List.length_append] at hBefore
  simp only [Finset.mem_insert, hne, false_or, List.length_append] at hAfter
  rcases lt_or_gt_of_ne hne with hji | hij
  · have hFixed := congrArg List.length (hFace.before_context hji).2
    constructor <;> omega
  · have hFixed := congrArg List.length (hFace.after_context hij).2
    constructor <;> omega

theorem rank_two_essential_gap_is_balanced_constant
    {m n N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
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
    {sequence : ℕ → Bool} {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    (hCert : RankCertificationFamilyHypotheses m n 2 N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n 2 N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n 2 N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (i j : Fin N) (hij : i < j) (hEssential : interacts i j)
    (M : List (Fin m × Bool))
    (hGap : (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ M) :
    ∃ letter : Fin m × Bool, M = List.replicate M.length letter ∧ M.length ≤ n / 2 := by
  classical
  by_contra hNonbalanced
  have hne : i ≠ j := ne_of_lt hij
  obtain ⟨hBodyJ₀, Mᵢ, hGapI, hNonbalancedI⟩ :=
      actual_rank_two_signed_face_preserves_nonbalanced_gap
    hm hn hbound hprev hCert hSigned ∅ i j (Finset.notMem_empty i) hij M hGap hNonbalanced
  obtain ⟨hBodyI₀, Mⱼ, hGapJ, hNonbalancedJ⟩ :=
      actual_rank_two_signed_face_preserves_nonbalanced_gap_left
    hm hn hbound hprev hCert hSigned ∅ i j (Finset.notMem_empty j) hij M hGap hNonbalanced
  simp only [Finset.insert_empty] at hBodyJ₀ hBodyI₀ hGapI hGapJ hNonbalancedI hNonbalancedJ
  have hBodyJ₁ := (actual_rank_two_signed_face_preserves_nonbalanced_gap
    hm hn hbound hprev hCert hSigned {j} i j (by simp only [Finset.mem_singleton, hne,
        not_false_eq_true])
      hij Mⱼ hGapJ hNonbalancedJ).1
  have hBodyI₁ := (actual_rank_two_signed_face_preserves_nonbalanced_gap_left
    hm hn hbound hprev hCert hSigned {i} i j (by simp only [Finset.mem_singleton, hne.symm,
        not_false_eq_true])
      hij Mᵢ hGapI hNonbalancedI).1
  have hCapsJ₀ := signed_cap_lengths_eq_of_unchanged_other_body hSigned ∅ i j
    (Finset.notMem_empty i) hne.symm (by simpa only [Finset.insert_empty] using hBodyJ₀)
  have hCapsJ₁ := signed_cap_lengths_eq_of_unchanged_other_body hSigned {j} i j
    (by simpa only [Finset.mem_singleton, not_false_eq_true] using hne) hne.symm hBodyJ₁
  have hCapsI₀ := signed_cap_lengths_eq_of_unchanged_other_body hSigned ∅ j i
    (Finset.notMem_empty j) hne (by simpa only [Finset.insert_empty] using hBodyI₀)
  have hCapsI₁ := signed_cap_lengths_eq_of_unchanged_other_body hSigned {i} j i
    (by simpa only [Finset.mem_singleton, not_false_eq_true] using hne.symm) hne hBodyI₁
  have hCases (T : Finset (Fin N)) (hT : T ⊆ {i, j}) : T = ∅ ∨ T = {i} ∨ T = {j} ∨ T = {i, j} := by
    by_cases hiT : i ∈ T
    · by_cases hjT : j ∈ T
      · exact Or.inr (Or.inr (Or.inr (Finset.Subset.antisymm hT (by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hiT
          · exact hjT))))
      · right
        left
        apply Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hiT)
        intro k hk
        have hkPair := hT hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkPair
        rcases hkPair with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact False.elim (hjT hk)
    · by_cases hjT : j ∈ T
      · right
        right
        left
        apply Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hjT)
        intro k hk
        have hkPair := hT hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkPair
        rcases hkPair with rfl | rfl
        · exact False.elim (hiT hk)
        · exact Finset.mem_singleton_self _
      · left
        apply Finset.Subset.antisymm ?_ (Finset.empty_subset _)
        intro k hk
        have hkPair := hT hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkPair
        rcases hkPair with rfl | rfl
        · exact False.elim (hiT hk)
        · exact False.elim (hjT hk)
  have hNoJ (T : Finset (Fin N)) (hT : T ⊆ {i, j}) :
      (signedLeft T j).length = (signedLeft (if i ∈ T then T.erase i else insert i T) j).length ∧
      (signedRight T j).length = (signedRight (if i ∈ T then T.erase i else insert i T)
          j).length := by
    rcases hCases T hT with rfl | rfl | rfl | rfl
    · simpa only [Finset.notMem_empty, ite_false] using hCapsJ₀
    · simpa [hne] using And.intro hCapsJ₀.1.symm hCapsJ₀.2.symm
    · simpa [hne] using hCapsJ₁
    · simpa [hne] using And.intro hCapsJ₁.1.symm hCapsJ₁.2.symm
  have hNoI (T : Finset (Fin N)) (hT : T ⊆ {i, j}) :
      (signedLeft T i).length = (signedLeft (if j ∈ T then T.erase j else insert j T) i).length ∧
      (signedRight T i).length = (signedRight (if j ∈ T then T.erase j else insert j T)
          i).length := by
    rcases hCases T hT with rfl | rfl | rfl | rfl
    · simpa only [Finset.notMem_empty, ite_false] using hCapsI₀
    · simpa [hne, hne.symm, Finset.pair_comm] using hCapsI₁
    · simpa [hne] using And.intro hCapsI₀.1.symm hCapsI₀.2.symm
    · simpa [hne, hne.symm, Finset.pair_comm] using And.intro hCapsI₁.1.symm hCapsI₁.2.symm
  obtain ⟨_, T, hT, hChange⟩ := (hPolicy.interaction i j).mp hEssential
  rcases hChange with hChange | hChange
  · rcases hChange with hleft | hright
    · exact hleft (hNoJ T hT).1
    · exact hright (hNoJ T hT).2
  · rcases hChange with hleft | hright
    · exact hleft (hNoI T hT).1
    · exact hright (hNoI T hT).2

private theorem constant_prefix_stops_before_different_letter
    {m : ℕ} (incoming run tail : List (Fin m × Bool))
    (c next : Fin m × Bool) (k : ℕ) (hk : 0 < k)
    (hRun : run = List.replicate k c) (hNext : next.1 ≠ c.1)
    (hMono : ∃ d l, incoming = List.replicate l d)
    (hPrefix : incoming <+: run ++ next :: tail) : incoming <+: run := by
  apply List.prefix_of_prefix_length_le hPrefix (List.prefix_append run (next :: tail))
  by_contra hLong
  obtain ⟨d, l, hIncoming⟩ := hMono
  have hRunPrefix : run <+: incoming := List.prefix_of_prefix_length_le
    (List.prefix_append run (next :: tail)) hPrefix (by omega)
  have hNextPrefix : run ++ [next] <+: incoming := List.prefix_of_prefix_length_le
    (show run ++ [next] <+: run ++ next :: tail from ⟨tail, by simp only [List.append_assoc,
        List.singleton_append]⟩)
    hPrefix (by simp only [List.length_append, List.length_singleton]; omega)
  have hcMem : c ∈ incoming := hRunPrefix.subset (by
    rw [hRun]; exact List.mem_replicate.mpr ⟨by omega, rfl⟩)
  have hnMem : next ∈ incoming := hNextPrefix.subset (by simp only [List.mem_append,
      List.mem_singleton, or_true])
  rw [hIncoming] at hcMem hnMem
  exact hNext (congrArg Prod.fst ((List.eq_of_mem_replicate hnMem).trans
    (List.eq_of_mem_replicate hcMem).symm))

private theorem rank_one_normalized_retained_prefixes_eq
    {m n : ℕ} (hn : Odd n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hCore : RankCoreHypotheses m n 1 triangles)
    (B : Bool → FreeGroup (Fin m)) (F : FreeGroup (Fin m))
    (run : List (Fin m × Bool)) (tails prefixes : Bool → List (Fin m × Bool))
    (hCan : ∀ t, B t ∈ canonicalWords n 1)
    (hNormal : ∀ t, B t = rankCanonicalForm n 1 (F * FreeGroup.mk (run ++ tails t)))
    (hOutput : ∀ t, (B t).toWord = prefixes t ++ tails t) : prefixes false = prefixes true := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators (m := m) n i))
  have hPrefixWord (t : Bool) : (FreeGroup.mk (prefixes t)).toWord = prefixes t := by
    have hReduced : FreeGroup.IsReduced (prefixes t) := FreeGroup.isReduced_toWord.infix
      ⟨[], tails t, by simpa only [List.nil_append] using (hOutput t).symm⟩
    rw [FreeGroup.toWord_mk, hReduced.reduce_eq]
  have hPrefixCan (t : Bool) : FreeGroup.mk (prefixes t) ∈ canonicalWords n 1 :=
    canonicalWords_one_subword n hn (B t) (FreeGroup.mk (prefixes t)) (hCan t)
      (by rw [hPrefixWord]; exact ⟨[], tails t, by simpa only [List.nil_append] using
          (hOutput t).symm⟩)
  have hClass (t : Bool) : f (FreeGroup.mk (prefixes t)) = f (F * FreeGroup.mk run) := by
    apply mul_right_cancel (b := f (FreeGroup.mk (tails t)))
    have hFactor : B t = FreeGroup.mk (prefixes t) * FreeGroup.mk (tails t) := by
      simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk (hOutput t)
    calc
      f (FreeGroup.mk (prefixes t)) * f (FreeGroup.mk (tails t)) = f (B t) := by rw [hFactor,
          map_mul]
      _ = f (F * FreeGroup.mk (run ++ tails t)) := by
        rw [hNormal]; exact rankCanonicalForm_preserves_coset hCore _
      _ = f (F * FreeGroup.mk run) * f (FreeGroup.mk (tails t)) := by
        rw [← FreeGroup.mul_mk]
        simp only [map_mul, mul_assoc]
  have hEqual := (rankOne_classify n hn (FreeGroup.mk (prefixes false))
    (FreeGroup.mk (prefixes true))).mpr ((hClass false).trans (hClass true).symm)
  rw [rankOne_fixed n hn _ (hPrefixCan false), rankOne_fixed n hn _ (hPrefixCan true)] at hEqual
  simpa only [hPrefixWord] using congrArg FreeGroup.toWord hEqual

/-- Two actual complementary observers known to lie in the same literal
prefix are compared there. Both ends may equal the prefix boundary. -/
private theorem rank_complement_witness_bounded_prefix_data_eq (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r) (L V : List (Fin m × Bool))
    (K : ℕ) (hV : V <+: (List.replicate K c.toWord).flatten)
    (hVlong : 46 * c.toWord.length ≤ V.length)
    (B C : FreeGroup (Fin m)) (hC : C ∈ canonicalWords n (r - 1))
    (common rightB rightC : List (Fin m × Bool))
    (hBword : B.toWord = common ++ rightB) (hCword : C.toWord = common ++ rightC)
    (p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ : FreeGroup (Fin m))
    (middle₁ tail₁ middle₂ tail₂ : List (Fin m × Bool))
    (o₁ o₂ : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (h₁ : RankComplementDiagramHypotheses m n r L V B p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ middle₁ tail₁ o₁
        c.toWord.length)
    (h₂ : RankComplementDiagramHypotheses m n r L V C p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₂ tail₂ o₂
        c.toWord.length)
    (hinside₁ : o₁.1.length + o₁.2.1.length ≤ common.length)
    (hinside₂ : o₂.1.length + o₂.2.1.length ≤ common.length) :
    o₁.1 = o₂.1 ∧ o₁.2.1 = o₂.2.1 ∧ b₁ = b₂ := by
  obtain ⟨x₁, hx₁, _, hx₁long, hp₁, hcoset₁⟩ := rank_complement_diagram_prefix_at_thirtyone
    m n hm hn hbound r hr hprev c hc L V K hV hVlong B p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ middle₁ tail₁ o₁ h₁
  obtain ⟨x₂, hx₂, _, hx₂long, hp₂, hcoset₂⟩ := rank_complement_diagram_prefix_at_thirtyone
    m n hm hn hbound r hr hprev c hc L V K hV hVlong C p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₂ tail₂ o₂ h₂
  have hp₁common : p₁.toWord ++ d₁₃.toWord ++ x₁ <+: common := by
    apply List.prefix_of_prefix_length_le hp₁ ⟨rightB, hBword.symm⟩
    have hlen := hx₁.length_le
    have hstop := h₁.contains_end
    simp only [List.length_append]
    omega
  have hp₁C : p₁.toWord ++ d₁₃.toWord ++ x₁ <+: C.toWord :=
    hp₁common.trans ⟨rightC, hCword.symm⟩
  have hprefix := (hprev (r - 1) le_rfl).eq_of_prefixes_of_coset_eq C hC
    (p₁.toWord ++ d₁₃.toWord ++ x₁) (p₂.toWord ++ d₂₃.toWord ++ x₂)
    hp₁C hp₂ (hcoset₁.trans hcoset₂.symm)
  have restrict (D : FreeGroup (Fin m)) (tail : List (Fin m × Bool))
      (o : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
      (hDword : D.toWord = common ++ tail)
      (hMax : IsMaximalRankOccurrence n r D o.1 o.2.1 o.2.2)
      (hInside : o.1.length + o.2.1.length ≤ common.length) :
      ∃ rest : List (Fin m × Bool),
        IsMaximalRankOccurrence n r (FreeGroup.mk common) o.1 o.2.1 rest := by
    have hData := (isMaximalRankOccurrence_iff n r D o.1 o.2.1 o.2.2).mp hMax
    have hPrefix : o.1 ++ o.2.1 <+: D.toWord :=
      ⟨o.2.2, by simpa only [List.append_assoc] using hData.2.1.symm⟩
    obtain ⟨rest, hCut⟩ := List.prefix_of_prefix_length_le hPrefix
      (show common <+: D.toWord from ⟨tail, hDword.symm⟩)
      (by simpa only [List.length_append] using hInside)
    have hReduced : FreeGroup.IsReduced common := FreeGroup.isReduced_toWord.infix
      ⟨[], tail, by simpa only [List.nil_append] using hDword.symm⟩
    have hCommonWord : (FreeGroup.mk common).toWord = common :=
      FreeGroup.toWord_mk.trans hReduced.reduce_eq
    refine ⟨rest, (isMaximalRankOccurrence_iff n r _ _ _ _).mpr
      ⟨hData.1, ?_, hData.2.2.1, ?_⟩⟩
    · simpa only [hCommonWord, List.append_assoc] using hCut.symm
    · intro L' u' R' hCandidate hFraction hStart hEnd
      have hCandidateCommon : common = L' ++ u' ++ R' := by
        simpa only [hCommonWord] using hCandidate
      have hCandidateD : D.toWord = L' ++ u' ++ (R' ++ tail) := by
        simpa only [hCandidateCommon, List.append_assoc] using hDword
      exact hData.2.2.2 L' u' (R' ++ tail) hCandidateD hFraction hStart hEnd
  obtain ⟨rest₁, hMax₁⟩ := restrict B rightB o₁ hBword h₁.maximal hinside₁
  obtain ⟨rest₂, hMax₂⟩ := restrict C rightC o₂ hCword h₂.maximal hinside₂
  have hend := congrArg List.length hprefix
  simp only [List.length_append] at hend
  have hx₁len := hx₁.length_le
  have hx₂len := hx₂.length_le
  have hstart₁ := h₁.contains_start
  have hstop₁ := h₁.contains_end
  have hstart₂ := h₂.contains_start
  have hstop₂ := h₂.contains_end
  obtain ⟨J₁, hperiod₁⟩ := h₁.fractional
  obtain ⟨J₂, hperiod₂⟩ := h₂.fractional
  have hsame : o₁.1 = o₂.1 ∧ o₁.2.1 = o₂.2.1 ∧ rest₁ = rest₂ := by
    by_contra hne
    have hsmall := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev
      (FreeGroup.mk common) o₁.1 o₁.2.1 rest₁ o₂.1 o₂.2.1 rest₂ hMax₁ hMax₂ hne
      b₁ b₂ h₁.relator h₂.relator J₁ J₂ hperiod₁ hperiod₂).1
    rw [h₁.period_length] at hsmall
    omega
  have hlongBody : 16 * b₁.toWord.length ≤ o₁.2.1.length := by
    rw [h₁.period_length]
    omega
  have hroot := eq_of_aligned_rank_periods_long n r (by omega) hr b₁ b₂ h₁.relator h₂.relator
    o₁.2.1 J₁ J₂ hperiod₁ (by simpa only [hsame.2.1] using hperiod₂) hlongBody
  exact ⟨hsame.1, hsame.2.1, hroot⟩

/-- The complete first right run fixes the actual complementary observer
even when the following letters differ. Each following generator is different
from that run; both known observer END bounds allow restriction to the common
normalized prefix without reading either following signed letter. -/
private theorem actual_rank_two_complement_data_eq_across_first_right_run_of_separate_next_letters
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
    (A B : Bool → FreeGroup (Fin m)) (a : FreeGroup (Fin m))
    (L u run : List (Fin m × Bool)) (tails : Bool → List (Fin m × Bool))
    (c : Fin m × Bool) (next : Bool → Fin m × Bool) (k : ℕ) (hk : 0 < k)
    (hRun : run = List.replicate k c) (hNext : ∀ t, (next t).1 ≠ c.1)
    (hA : ∀ t, A t ∈ canonicalWords n 1) (ha : a ^ n ∈ relators n 2)
    (hMax : ∀ t, IsMaximalRankOccurrence n 2 (A t) L u (run ++ next t :: tails t))
    (K : ℕ) (hPeriod : u <+: (List.replicate K a.toWord).flatten)
    (hLow : 16 * a.toWord.length ≤ u.length)
    (hHigh : u.length ≤ (n - 46) * a.toWord.length)
    (hB : ∀ t, B t = rankCanonicalForm n 1
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk (run ++ next t :: tails t)))
    (observer : Bool → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (root : Bool → FreeGroup (Fin m))
    (hOld : ∀ t, ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n 2 L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
        (B t) p d₁ d₂ d₃ e (root t) middle tail (observer t) a.toWord.length) :
    ∃ common : List (Fin m × Bool),
      (B false).toWord = common ++ next false :: tails false ∧
      (B true).toWord = common ++ next true :: tails true ∧
      (observer false).1.length + (observer false).2.1.length ≤ common.length ∧
      (observer true).1.length + (observer true).2.1.length ≤ common.length ∧
      (observer false).1 = (observer true).1 ∧
      (observer false).2.1 = (observer true).2.1 ∧ root false = root true := by
  classical
  have hcores : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  choose P Q d₁ d₂ d₃ e₁ e₂ e₃ middle hRight hFresh hMiddle hDSelected hESelected using
    (fun t => exists_actual_selected_rank_two_face_diagram hm hn hbound hprev
      (A t) (B t) a L u (run ++ next t :: tails t) (hA t) ha (hMax t)
      K hPeriod hLow hHigh (hB t) (observer t) (root t) (hOld t))
  have hShape (t : Bool) : ∃ x y S T, (e₁ t).toWord = List.replicate S x ∧
      (e₂ t).toWord = List.replicate T y := by
    obtain ⟨H, J, p, q, X, hH, hJ, hTuple⟩ := hESelected t
    have hSelected := rankOne_selected_correction_shape (by omega : 0 < m) hn
      (hprev 1 le_rfl) H J p q X (e₁ t) (e₂ t) (e₃ t) hH hJ hTuple
    obtain ⟨x, S, hS⟩ := hSelected.left
    obtain ⟨y, T, hT⟩ := hSelected.right
    exact ⟨x, y, S, T, hS, hT⟩
  choose x y S T hE₁ hE₂ using hShape
  have hRest (t : Bool) : ∃ rest, run = (e₂ t).toWord ++ rest ∧
      (Q t).toWord = rest ++ next t :: tails t := by
    obtain ⟨rest, hRest⟩ := constant_prefix_stops_before_different_letter
      (e₂ t).toWord run (tails t) c (next t) k hk hRun (hNext t) ⟨y t, T t, hE₂ t⟩
        ⟨(Q t).toWord, (hRight t).symm⟩
    refine ⟨rest, hRest.symm, ?_⟩
    apply List.append_cancel_left (as := (e₂ t).toWord)
    simpa only [← hRest, List.append_assoc] using (hRight t).symm
  choose rest hRunCut hTailCut using hRest
  let outputPrefix (t : Bool) := (P t).toWord ++ (d₃ t).toWord ++ middle t ++ (e₃ t).toWord ++
      rest t
  have hOutput (t : Bool) : (B t).toWord = outputPrefix t ++ next t :: tails t := by
    simpa only [outputPrefix, hTailCut, List.append_assoc] using (hFresh t).word
  have hCanB (t : Bool) : B t ∈ canonicalWords n 1 := by
    rw [hB]; exact rankCanonicalForm_mem (hcores 1 le_rfl) _
  have hPrefixEqual : outputPrefix false = outputPrefix true :=
    rank_one_normalized_retained_prefixes_eq hn (hcores 1 le_rfl) B
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u) run
      (fun t => next t :: tails t) outputPrefix hCanB (by simpa only [mul_assoc] using hB) hOutput
  have hPos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun hz =>
    (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hz))
  have huNe : u ≠ [] := by intro hz; rw [hz, List.length_nil] at hLow; omega
  have huFull : u <+: (List.replicate n a.toWord).flatten :=
    prefix_replicate_of_prefix_length_le a.toWord u K n hPeriod
      (hHigh.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46)))
  have hEnd (t : Bool) : (observer t).1.length + (observer t).2.1.length ≤ (outputPrefix
      t).length := by
    obtain ⟨H, J, p, q, X, hH, hJ, hTuple⟩ := hESelected t
    have hReal := ((hprev 1 le_rfl).triangle H hH J hJ).1
    rw [hTuple] at hReal
    obtain ⟨I, hOwnPeriod⟩ := (hFresh t).fractional
    have hSource := ((isMaximalRankOccurrence_iff n 2 (A t) L u
      (run ++ next t :: tails t)).mp (hMax t)).2.1
    have hEndpoint := selected_rank_two_face_complement_right_endpoint hn hbound
      (A t) (B t) a ((a ^ n)⁻¹ * FreeGroup.mk u) H J p q X
      (e₁ t) (e₂ t) (e₃ t) (root t) ha hH hJ hReal
      (x t) (y t) (S t) (T t) (hE₁ t) (hE₂ t)
      L u (Q t).toWord (d₂ t).toWord ((P t).toWord ++ (d₃ t).toWord)
      (middle t) (observer t).1 (observer t).2.1 (observer t).2.2
      (by simpa only [hRight, List.append_assoc] using hSource)
      huFull huNe rfl (hFresh t).raw
      (by simpa only [List.append_assoc] using (hFresh t).word)
      (by have hLong := hMiddle t; omega) (hFresh t).maximal (hFresh t).relator
      I hOwnPeriod (hFresh t).period_length
      (by simpa only [List.length_append] using (hFresh t).contains_start)
      (by simpa only [List.length_append] using (hFresh t).contains_end)
    rcases hEndpoint with ⟨hUnchanged, hEnd⟩ | ⟨_, _, _, _, hEnd⟩
    · have hCapLength := congrArg List.length hUnchanged
      simp only [List.length_append] at hCapLength hEnd
      simp only [outputPrefix, List.length_append]
      omega
    · simp only [List.length_append] at hEnd
      simp only [outputPrefix, List.length_append]
      omega
  have hcyc := (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) a ha).2
  obtain ⟨hV, hVLength⟩ := complement_prefix_and_length a hcyc n u K hPeriod
    (hHigh.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46))) ((a ^ n)⁻¹ * FreeGroup.mk u) rfl
  have hVLong : 46 * a.toWord.length ≤ ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length := by
    have hN : n * a.toWord.length = (n - 46) * a.toWord.length + 46 * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
    omega
  have hInv : a⁻¹ ^ n ∈ relators n 2 := by
    simpa only [inv_pow] using relators_inv_of_core n 2 (by omega) (by omega) hcores (a ^ n) ha
  have hEndTrue : (observer true).1.length + (observer true).2.1.length ≤
      (outputPrefix false).length := by
    rw [hPrefixEqual]
    exact hEnd true
  refine ⟨outputPrefix false, hOutput false, ?_, hEnd false, hEndTrue, ?_⟩
  · simpa only [hPrefixEqual] using hOutput true
  · exact rank_complement_witness_bounded_prefix_data_eq m n hm hn hbound 2 (by omega) hcores
      a⁻¹ hInv L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord n
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hV)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hVLong)
      (B false) (B true) (hCanB true) (outputPrefix false)
      (next false :: tails false) (next true :: tails true) (hOutput false)
      (by simpa only [hPrefixEqual] using hOutput true)
      (P false) (d₁ false) (d₂ false) (d₃ false) (e₁ false) (root false)
      (P true) (d₁ true) (d₂ true) (d₃ true) (e₁ true) (root true)
      (middle false) ((e₃ false).toWord ++ (Q false).toWord)
      (middle true) ((e₃ true).toWord ++ (Q true).toWord) (observer false) (observer true)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hFresh false)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hFresh true)
      (hEnd false) hEndTrue

/-- Processing the last common mark is local across different external tails
once the complete first right syllable and its following letter are shared.
Both observers and both selected correcting tuples are the actual ones. -/
private theorem actual_rank_two_complement_data_eq_across_first_right_run
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
    (A B : Bool → FreeGroup (Fin m)) (a : FreeGroup (Fin m))
    (L u run : List (Fin m × Bool)) (tails : Bool → List (Fin m × Bool))
    (c next : Fin m × Bool) (k : ℕ) (hk : 0 < k)
    (hRun : run = List.replicate k c) (hNext : next.1 ≠ c.1)
    (hA : ∀ t, A t ∈ canonicalWords n 1) (ha : a ^ n ∈ relators n 2)
    (hMax : ∀ t, IsMaximalRankOccurrence n 2 (A t) L u (run ++ next :: tails t))
    (K : ℕ) (hPeriod : u <+: (List.replicate K a.toWord).flatten)
    (hLow : 16 * a.toWord.length ≤ u.length)
    (hHigh : u.length ≤ (n - 46) * a.toWord.length)
    (hB : ∀ t, B t = rankCanonicalForm n 1
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk (run ++ next :: tails t)))
    (observer : Bool → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (root : Bool → FreeGroup (Fin m))
    (hOld : ∀ t, ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n 2 L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
        (B t) p d₁ d₂ d₃ e (root t) middle tail (observer t) a.toWord.length) :
    ∃ common : List (Fin m × Bool),
      (B false).toWord = common ++ tails false ∧ (B true).toWord = common ++ tails true ∧
      (observer false).1.length + (observer false).2.1.length < common.length ∧
      (observer false).1 = (observer true).1 ∧
      (observer false).2.1 = (observer true).2.1 ∧ root false = root true := by
  obtain ⟨common, hFalse, hTrue, hEnd, _hOtherEnd, hData⟩ :=
    actual_rank_two_complement_data_eq_across_first_right_run_of_separate_next_letters
      hm hn hbound hprev A B a L u run tails c (fun _ => next) k hk hRun
        (fun _ => hNext) hA ha hMax K hPeriod hLow hHigh hB observer root hOld
  refine ⟨common ++ [next], ?_, ?_, ?_, hData⟩
  · simpa only [List.append_assoc, List.singleton_append] using hFalse
  · simpa only [List.append_assoc, List.singleton_append] using hTrue
  · simp only [List.length_append, List.length_singleton]
    omega

/-- A nonconstant shared right gap supplies the actual first-run cut used
above. No eligible sentinel or periodic guard is assumed inside that gap. -/
private theorem actual_rank_two_complement_data_eq_across_nonconstant_right_gap
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
    (A B : Bool → FreeGroup (Fin m)) (a : FreeGroup (Fin m))
    (L u gap : List (Fin m × Bool)) (tails : Bool → List (Fin m × Bool))
    (hNonconstant : ¬∃ c : Fin m × Bool, gap = List.replicate gap.length c)
    (hA : ∀ t, A t ∈ canonicalWords n 1) (ha : a ^ n ∈ relators n 2)
    (hMax : ∀ t, IsMaximalRankOccurrence n 2 (A t) L u (gap ++ tails t))
    (K : ℕ) (hPeriod : u <+: (List.replicate K a.toWord).flatten)
    (hLow : 16 * a.toWord.length ≤ u.length)
    (hHigh : u.length ≤ (n - 46) * a.toWord.length)
    (hB : ∀ t, B t = rankCanonicalForm n 1
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk (gap ++ tails t)))
    (observer : Bool → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (root : Bool → FreeGroup (Fin m))
    (hOld : ∀ t, ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n 2 L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
        (B t) p d₁ d₂ d₃ e (root t) middle tail (observer t) a.toWord.length) :
    ∃ common : List (Fin m × Bool),
      (B false).toWord = common ++ tails false ∧ (B true).toWord = common ++ tails true ∧
      (observer false).1.length + (observer false).2.1.length < common.length ∧
      (observer false).1 = (observer true).1 ∧
      (observer false).2.1 = (observer true).2.1 ∧ root false = root true := by
  have hGapNe : gap ≠ [] := by
    intro hNil
    exact hNonconstant ⟨(⟨0, by omega⟩, false), by simp only [hNil, List.length_nil,
        List.replicate_zero]⟩
  have hSource := ((isMaximalRankOccurrence_iff n 2 (A false) L u (gap ++ tails false)).mp
      (hMax false)).2.1
  have hGapReduced : FreeGroup.IsReduced gap := FreeGroup.isReduced_toWord.infix
    ⟨L ++ u, tails false, by simpa only [List.append_assoc] using hSource.symm⟩
  obtain ⟨c, k, rest, hk, hGap, hNext, _⟩ :=
    RankOneSeamDecomposition.exists_initial_run gap hGapReduced hGapNe
  have hRestNe : rest ≠ [] := by
    intro hNil
    apply hNonconstant
    refine ⟨c, ?_⟩
    have hLength : gap.length = k := by
      simpa only [hNil, List.append_nil, List.length_replicate] using congrArg List.length hGap
    rw [hLength]
    simpa only [hNil, List.append_nil, List.length_replicate] using hGap
  cases rest with
  | nil => exact False.elim (hRestNe rfl)
  | cons next more =>
    obtain ⟨common, hFalse, hTrue, hEnd, hData⟩ :=
      actual_rank_two_complement_data_eq_across_first_right_run hm hn hbound hprev
      A B a L u (List.replicate k c) (fun t => more ++ tails t) c next k hk rfl
      (hNext next rfl) hA ha
      (by simpa only [hGap, List.append_assoc, List.cons_append] using hMax)
      K hPeriod hLow hHigh
      (by simpa only [hGap, List.append_assoc, List.cons_append] using hB)
      observer root hOld
    exact ⟨common ++ more, by simpa only [List.append_assoc] using hFalse,
      by simpa only [List.append_assoc] using hTrue,
      by simp only [List.length_append]; omega, hData⟩

section RankTwoCompletePrefixCube

variable {m n N M : ℕ}
    {E : Fin N → Fin N → Prop} {otherE : Fin M → Fin M → Prop}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    (h : RankCertificationSignedFamilyHypotheses m n 2 N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hother : RankCertificationSignedFamilyHypotheses m n 2 M otherE otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots)
    (hupper : ∀ T i, i ∉ T → (familyOcc T i).2.1.length ≤
      (n - 46) * (familyRoots T i).toWord.length)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)

include h hother hupper hm hn hbound hprev in
/-- Include the last sentinel's processed bit in the actual prefix cube.
The only extra geometric datum is the unchanged nonconstant right gap. -/
theorem rank_two_signed_prefix_cube_through_last_sentinel
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : StrictMono f) (hg : StrictMono g) (sentinel : Fin N) (otherSentinel : Fin M)
    (hbefore : ∀ k, f k < sentinel) (hotherBefore : ∀ k, g k < otherSentinel)
    (hsentinel : (signedOcc ∅ sentinel).1 = (otherSignedOcc ∅ otherSentinel).1 ∧
      (signedOcc ∅ sentinel).2.1 = (otherSignedOcc ∅ otherSentinel).2.1 ∧
      signedRoots ∅ sentinel = otherSignedRoots ∅ otherSentinel)
    (hinitial : ∀ k, (signedOcc ∅ (f k)).1 = (otherSignedOcc ∅ (g k)).1 ∧
      (signedOcc ∅ (f k)).2.1 = (otherSignedOcc ∅ (g k)).2.1 ∧
      signedRoots ∅ (f k) = otherSignedRoots ∅ (g k))
    (gap oldTail newTail : List (Fin m × Bool))
    (hGap : ¬∃ c : Fin m × Bool, gap = List.replicate gap.length c)
    (hOldRight : (signedOcc ∅ sentinel).2.2 = gap ++ oldTail)
    (hNewRight : (otherSignedOcc ∅ otherSentinel).2.2 = gap ++ newTail) :
    ∀ (T : Finset (Fin K)) (turnLast : Bool),
      let S := if turnLast then insert sentinel (T.image f) else T.image f
      let S' := if turnLast then insert otherSentinel (T.image g) else T.image g
      ∃ Q : List (Fin m × Bool),
        (words S).toWord = Q ++ oldTail ∧ (otherWords S').toWord = Q ++ newTail ∧
        (signedOcc S sentinel).1.length + (signedOcc S sentinel).2.1.length < Q.length ∧
        (∀ k, (signedOcc S (f k)).1 = (otherSignedOcc S' (g k)).1 ∧
          (signedOcc S (f k)).2.1 = (otherSignedOcc S' (g k)).2.1 ∧
          signedRoots S (f k) = otherSignedRoots S' (g k)) ∧
        (signedOcc S sentinel).1 = (otherSignedOcc S' otherSentinel).1 ∧
        (signedOcc S sentinel).2.1 = (otherSignedOcc S' otherSentinel).2.1 ∧
        signedRoots S sentinel = otherSignedRoots S' otherSentinel := by
  classical
  have hcores : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hGapNe : gap ≠ [] := by
    intro hNil
    exact hGap ⟨(⟨0, by omega⟩, false), by simp only [hNil, List.length_nil, List.replicate_zero]⟩
  intro T turnLast
  let S := T.image f
  let S' := T.image g
  have hLeftMask : ∀ i ∈ S, i < sentinel := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hbefore k
  have hOtherLeftMask : ∀ i ∈ S', i < otherSentinel := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hotherBefore k
  have hi : sentinel ∉ S := fun hi => (lt_irrefl sentinel) (hLeftMask sentinel hi)
  have hi' : otherSentinel ∉ S' := fun hi => (lt_irrefl otherSentinel) (hOtherLeftMask
      otherSentinel hi)
  obtain ⟨Q, hWord, hOtherWord, hEarlier⟩ := rank_signed_prefix_cubes_eq_of_marked_sentinel
    h hother hupper hm hn hbound (by omega : 0 < 2) hcores f g hf hg sentinel otherSentinel
    hbefore hotherBefore hsentinel hinitial T
  change (words S).toWord = Q ++ (signedOcc ∅ sentinel).2.2 at hWord
  change (otherWords S').toWord = Q ++ (otherSignedOcc ∅ otherSentinel).2.2 at hOtherWord
  have hRight : (signedOcc S sentinel).2.2 = gap ++ oldTail :=
    (h.right_context_and_cap_eq_empty_of_left_mask sentinel S hLeftMask).1.trans hOldRight
  have hRight' : (otherSignedOcc S' otherSentinel).2.2 = gap ++ newTail :=
    (hother.right_context_and_cap_eq_empty_of_left_mask otherSentinel S' hOtherLeftMask).1.trans
        hNewRight
  have hWordCut : (words S).toWord = (Q ++ gap) ++ oldTail := by
    simpa only [hOldRight, List.append_assoc] using hWord
  have hOtherWordCut : (otherWords S').toWord = (Q ++ gap) ++ newTail := by
    simpa only [hNewRight, List.append_assoc] using hOtherWord
  have hEnd : (signedOcc S sentinel).1.length + (signedOcc S sentinel).2.1.length = Q.length := by
    have hSource := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (h.side S sentinel).maximal).2.1
    have hLen := congrArg List.length (hSource.symm.trans hWordCut)
    simp only [hRight, List.length_append] at hLen
    omega
  obtain ⟨tail, _, _, hTail, hTransferred⟩ := (show IsMaximalRankOccurrence _ _ _ _ _ _ from
      (h.side S sentinel).maximal).in_common_prefix
    m n hm hn hbound 2 hcores (words S) (otherWords S')
    (signedOcc S sentinel).1 (signedOcc S sentinel).2.1 (signedOcc S sentinel).2.2
    (Q ++ gap) oldTail newTail hWordCut hOtherWordCut
    (by simp only [List.length_append]; have := List.length_pos_iff.mpr hGapNe; omega)
  have hTailEq : tail = gap := by
    apply List.append_cancel_right (bs := oldTail)
    exact hTail.symm.trans hRight
  obtain ⟨I, hPeriod⟩ := (h.side S sentinel).fractional
  obtain ⟨I', hPeriod'⟩ := (hother.side S' otherSentinel).fractional
  have hSourceData := maximal_rank_occurrence_data_eq_of_common_context n 2 (by omega) (by omega)
    (otherWords S')
    ((signedOcc S sentinel).1, (signedOcc S sentinel).2.1, tail ++ newTail)
    (otherSignedOcc S' otherSentinel) (signedRoots S sentinel) (otherSignedRoots S' otherSentinel)
    I I' hTransferred (hother.side S' otherSentinel).maximal
    (h.side S sentinel).relator (hother.side S' otherSentinel).relator hPeriod hPeriod'
    (by simpa only [(h.side S sentinel).period_length] using (h.side S sentinel).lower)
    (Or.inr (by simpa only [hTailEq] using hRight'.symm))
  have hSourceLeft : (signedOcc S sentinel).1 = (otherSignedOcc S' otherSentinel).1 :=
    congrArg (fun o => o.1) hSourceData.1
  have hSourceBody : (signedOcc S sentinel).2.1 = (otherSignedOcc S' otherSentinel).2.1 :=
    congrArg (fun o => o.2.1) hSourceData.1
  cases turnLast with
  | false =>
    refine ⟨Q ++ gap, hWordCut, hOtherWordCut, ?_, hEarlier, hSourceLeft, hSourceBody,
        hSourceData.2⟩
    change (signedOcc S sentinel).1.length + (signedOcc S sentinel).2.1.length < (Q ++ gap).length
    simp only [List.length_append]
    have := List.length_pos_iff.mpr hGapNe
    omega
  | true =>
    let source : Bool → FreeGroup (Fin m) := fun t => if t then otherWords S' else words S
    let target : Bool → FreeGroup (Fin m) := fun t => if t then otherWords (insert otherSentinel
        S') else words (insert sentinel S)
    let tails : Bool → List (Fin m × Bool) := fun t => if t then newTail else oldTail
    let observer := fun t : Bool => if t then otherSignedOcc (insert otherSentinel S')
        otherSentinel else signedOcc (insert sentinel S) sentinel
    let root := fun t : Bool => if t then otherSignedRoots (insert otherSentinel S') otherSentinel
        else signedRoots (insert sentinel S) sentinel
    have hOrig := (h.side S sentinel).unprocessed hi
    have hOtherOrig := (hother.side S' otherSentinel).unprocessed hi'
    have hFamilyPeriod : (familyRoots S sentinel).toWord.length = lengths sentinel := by
      simpa only [hOrig.2] using (h.side S sentinel).period_length
    have hOtherFamilyPeriod : (otherFamilyRoots S' otherSentinel).toWord.length = otherLengths
        otherSentinel := by
      simpa only [hOtherOrig.2] using (hother.side S' otherSentinel).period_length
    have hSourceCan : ∀ t, source t ∈ canonicalWords n 1 := by
      intro t; cases t
      · exact (h.side S sentinel).canonical
      · exact (hother.side S' otherSentinel).canonical
    have hMax : ∀ t, IsMaximalRankOccurrence n 2 (source t)
        (signedOcc S sentinel).1 (signedOcc S sentinel).2.1 (gap ++ tails t) := by
      intro t; cases t
      · simpa only [source, tails, Bool.false_eq_true, ite_false, hRight] using (h.side S
          sentinel).maximal
      · simpa only [source, tails, ite_true, hSourceLeft, hSourceBody, hRight'] using (hother.side
          S' otherSentinel).maximal
    have hNormal : ∀ t, target t = rankCanonicalForm n 1
        (FreeGroup.mk (signedOcc S sentinel).1 * (signedRoots S sentinel ^ n)⁻¹ *
          FreeGroup.mk (signedOcc S sentinel).2.1 * FreeGroup.mk (gap ++ tails t)) := by
      intro t; cases t
      · simpa only [target, tails, Bool.false_eq_true, ite_false, hi, hRight] using (h.side S
          sentinel).output
      · simpa only [target, tails, ite_true, hi', ite_false, hSourceLeft, hSourceBody,
          hSourceData.2, hRight'] using
          (hother.side S' otherSentinel).output
    have hDiagram : ∀ t, ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
        RankComplementDiagramHypotheses m n 2 (signedOcc S sentinel).1
          ((signedRoots S sentinel ^ n)⁻¹ * FreeGroup.mk (signedOcc S sentinel).2.1).toWord
          (target t) p d₁ d₂ d₃ e (root t) middle tail (observer t) (signedRoots S
              sentinel).toWord.length := by
      intro t; cases t
      · obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hDiagram⟩ := h.processed_diagram
          (insert sentinel S) sentinel (Finset.mem_insert_self _ _)
        exact ⟨p, d₁, d₂, d₃, e, middle, tail, by
          simpa only [target, root, observer, Bool.false_eq_true, ite_false, Finset.erase_insert hi,
            hOrig.1, hOrig.2, hFamilyPeriod] using hDiagram⟩
      · obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hDiagram⟩ := hother.processed_diagram
          (insert otherSentinel S') otherSentinel (Finset.mem_insert_self _ _)
        exact ⟨p, d₁, d₂, d₃, e, middle, tail, by
          simpa only [target, root, observer, ite_true, Finset.erase_insert hi', hSourceLeft,
              hSourceBody,
            hSourceData.2, hOtherOrig.1, hOtherOrig.2, hOtherFamilyPeriod] using hDiagram⟩
    obtain ⟨nextQ, hNewWord, hOtherNewWord, hNewEnd, hOwn⟩ :=
      actual_rank_two_complement_data_eq_across_nonconstant_right_gap hm hn hbound hprev
        source target (signedRoots S sentinel) (signedOcc S sentinel).1 (signedOcc S sentinel).2.1
        gap tails hGap hSourceCan (h.side S sentinel).relator hMax I hPeriod
        (by simpa only [(h.side S sentinel).period_length] using (h.side S sentinel).lower)
        (by simpa only [hOrig.1, hOrig.2] using hupper S sentinel hi)
        hNormal observer root hDiagram
    change (words (insert sentinel S)).toWord = nextQ ++ oldTail at hNewWord
    change (otherWords (insert otherSentinel S')).toWord = nextQ ++ newTail at hOtherNewWord
    change (signedOcc (insert sentinel S) sentinel).1.length +
      (signedOcc (insert sentinel S) sentinel).2.1.length < nextQ.length at hNewEnd
    change (signedOcc (insert sentinel S) sentinel).1 =
        (otherSignedOcc (insert otherSentinel S') otherSentinel).1 ∧
      (signedOcc (insert sentinel S) sentinel).2.1 =
        (otherSignedOcc (insert otherSentinel S') otherSentinel).2.1 ∧
      signedRoots (insert sentinel S) sentinel =
        otherSignedRoots (insert otherSentinel S') otherSentinel at hOwn
    refine ⟨nextQ, hNewWord, hOtherNewWord, hNewEnd, ?_, hOwn⟩
    intro k
    have hFace := h.face S sentinel hi (f k) (ne_of_lt (hbefore k))
    have hOtherFace := hother.face S' otherSentinel hi' (g k) (ne_of_lt (hotherBefore k))
    have hCurrentLeft : (signedOcc (insert sentinel S) (f k)).1 =
        (otherSignedOcc (insert otherSentinel S') (g k)).1 :=
      (hFace.before_context (hbefore k)).1.trans
        ((hEarlier k).1.trans (hOtherFace.before_context (hotherBefore k)).1.symm)
    have hEarlierEnd := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (h.side (insert sentinel S)
        (f k)).maximal).end_lt_of_start_lt
      _ _ _ _ _ _ _ (h.side (insert sentinel S) sentinel).maximal
      (h.ordered (insert sentinel S) (hbefore k))
    obtain ⟨tail, _, _, _, hTransferred⟩ := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (h.side
        (insert sentinel S) (f k)).maximal).in_common_prefix
      m n hm hn hbound 2 hcores (words (insert sentinel S)) (otherWords (insert otherSentinel S'))
      (signedOcc (insert sentinel S) (f k)).1 (signedOcc (insert sentinel S) (f k)).2.1
      (signedOcc (insert sentinel S) (f k)).2.2 nextQ oldTail newTail hNewWord hOtherNewWord
          (by omega)
    obtain ⟨J, hp⟩ := (h.side (insert sentinel S) (f k)).fractional
    obtain ⟨J', hp'⟩ := (hother.side (insert otherSentinel S') (g k)).fractional
    have hData := maximal_rank_occurrence_data_eq_of_common_context n 2 (by omega) (by omega)
      (otherWords (insert otherSentinel S'))
      ((signedOcc (insert sentinel S) (f k)).1, (signedOcc (insert sentinel S) (f k)).2.1,
          tail ++ newTail)
      (otherSignedOcc (insert otherSentinel S') (g k))
      (signedRoots (insert sentinel S) (f k)) (otherSignedRoots (insert otherSentinel S') (g k))
      J J' hTransferred (hother.side (insert otherSentinel S') (g k)).maximal
      (h.side (insert sentinel S) (f k)).relator (hother.side (insert otherSentinel S')
          (g k)).relator hp hp'
      (by simpa only [(h.side (insert sentinel S) (f k)).period_length] using (h.side
          (insert sentinel S) (f k)).lower)
      (Or.inl hCurrentLeft)
    exact ⟨congrArg (fun o => o.1) hData.1, congrArg (fun o => o.2.1) hData.1, hData.2⟩

private theorem image_prefix_mask_split_last {ι : Type*} [DecidableEq ι] {K : ℕ}
    (f : Fin (K + 1) → ι) (T : Finset (Fin (K + 1))) :
    T.image f = if Fin.last K ∈ T then
      insert (f (Fin.last K)) ((Finset.univ.filter (fun k : Fin K => k.castSucc ∈ T)).image
        (fun k => f k.castSucc))
      else (Finset.univ.filter (fun k : Fin K => k.castSucc ∈ T)).image (fun k => f k.castSucc)
          := by
  classical
  have hMem (i : ι) : i ∈ T.image f ↔
      (Fin.last K ∈ T ∧ i = f (Fin.last K)) ∨
        i ∈ (Finset.univ.filter (fun k : Fin K => k.castSucc ∈ T)).image (fun k => f k.castSucc)
            := by
    constructor
    · intro hi
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
      by_cases hLast : q = Fin.last K
      · exact Or.inl ⟨by simpa only [hLast] using hq, by rw [hLast]⟩
      · have hqVal : q.val < K := by
          have hqBound := q.isLt
          by_contra hnot
          exact hLast (Fin.ext (by change q.val = K; omega))
        let k : Fin K := ⟨q.val, hqVal⟩
        have hCast : k.castSucc = q := Fin.ext rfl
        exact Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa only [hCast] using hq⟩, congrArg f hCast⟩)
    · rintro (⟨hLast, rfl⟩ | hImage)
      · exact Finset.mem_image.mpr ⟨Fin.last K, hLast, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hImage
        exact Finset.mem_image.mpr ⟨k.castSucc, (Finset.mem_filter.mp hk).2, rfl⟩
  ext i
  rw [hMem]
  split_ifs with hLast
  · simp only [hLast, true_and, Finset.mem_insert]
  · simp only [hLast, false_and, false_or]

include h hother hupper hm hn hbound hprev in
/-- The complete initial index window, in the exact all-mask format read by
the existing eight-row and interaction projections. -/
theorem rank_two_signed_complete_prefix_cubes_with_last_end
    {K : ℕ} (hKN : K + 1 ≤ N) (hKM : K + 1 ≤ M)
    (hinitial : ∀ q : Fin (K + 1),
      (signedOcc ∅ (Fin.castLE hKN q)).1 = (otherSignedOcc ∅ (Fin.castLE hKM q)).1 ∧
      (signedOcc ∅ (Fin.castLE hKN q)).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM q)).2.1 ∧
      signedRoots ∅ (Fin.castLE hKN q) = otherSignedRoots ∅ (Fin.castLE hKM q))
    (gap oldTail newTail : List (Fin m × Bool))
    (hGap : ¬∃ c : Fin m × Bool, gap = List.replicate gap.length c)
    (hOldRight : (signedOcc ∅ (Fin.castLE hKN (Fin.last K))).2.2 = gap ++ oldTail)
    (hNewRight : (otherSignedOcc ∅ (Fin.castLE hKM (Fin.last K))).2.2 = gap ++ newTail) :
    ∀ T : Finset (Fin (K + 1)), ∃ Q : List (Fin m × Bool),
      (words (T.image (Fin.castLE hKN))).toWord = Q ++ oldTail ∧
      (otherWords (T.image (Fin.castLE hKM))).toWord = Q ++ newTail ∧
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN (Fin.last K))).1.length +
        (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN (Fin.last K))).2.1.length < Q.length ∧
      ∀ q : Fin (K + 1),
        (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).1 =
          (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).1 ∧
        (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).2.1 =
          (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).2.1 ∧
        signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN q) =
          otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM q) := by
  classical
  let f : Fin K → Fin N := fun k => Fin.castLE hKN k.castSucc
  let g : Fin K → Fin M := fun k => Fin.castLE hKM k.castSucc
  have hf : StrictMono f := by intro i j hij; exact hij
  have hg : StrictMono g := by intro i j hij; exact hij
  have hBefore : ∀ k, f k < Fin.castLE hKN (Fin.last K) := fun k => k.isLt
  have hOtherBefore : ∀ k, g k < Fin.castLE hKM (Fin.last K) := fun k => k.isLt
  intro T
  let U := Finset.univ.filter (fun k : Fin K => k.castSucc ∈ T)
  let turnLast := if Fin.last K ∈ T then true else false
  have hMaskOld : (if turnLast then insert (Fin.castLE hKN (Fin.last K)) (U.image f) else U.image
      f) =
      T.image (Fin.castLE hKN) := by
    rw [image_prefix_mask_split_last]
    by_cases hLast : Fin.last K ∈ T <;>
      simp only [turnLast, U, f, hLast, ite_true, ite_false, Bool.false_eq_true]
  have hMaskNew : (if turnLast then insert (Fin.castLE hKM (Fin.last K)) (U.image g) else U.image
      g) =
      T.image (Fin.castLE hKM) := by
    rw [image_prefix_mask_split_last]
    by_cases hLast : Fin.last K ∈ T <;>
      simp only [turnLast, U, g, hLast, ite_true, ite_false, Bool.false_eq_true]
  have hCube := rank_two_signed_prefix_cube_through_last_sentinel h hother hupper hm hn hbound hprev
    f g hf hg (Fin.castLE hKN (Fin.last K)) (Fin.castLE hKM (Fin.last K))
    hBefore hOtherBefore (hinitial (Fin.last K)) (fun k => hinitial k.castSucc)
    gap oldTail newTail hGap hOldRight hNewRight U turnLast
  simp only [hMaskOld, hMaskNew] at hCube
  obtain ⟨Q, hWord, hOtherWord, hEnd, hEarlier, hOwn⟩ := hCube
  refine ⟨Q, hWord, hOtherWord, hEnd, ?_⟩
  intro q
  by_cases hLast : q = Fin.last K
  · simpa only [hLast] using hOwn
  · have hqVal : q.val < K := by
      have hqBound := q.isLt
      by_contra hnot
      exact hLast (Fin.ext (by change q.val = K; omega))
    let k : Fin K := ⟨q.val, hqVal⟩
    have hCast : k.castSucc = q := Fin.ext rfl
    simpa only [f, g, hCast] using hEarlier k

include h hother hupper hm hn hbound hprev in
theorem rank_two_signed_complete_prefix_cubes
    {K : ℕ} (hKN : K + 1 ≤ N) (hKM : K + 1 ≤ M)
    (hinitial : ∀ q : Fin (K + 1),
      (signedOcc ∅ (Fin.castLE hKN q)).1 = (otherSignedOcc ∅ (Fin.castLE hKM q)).1 ∧
      (signedOcc ∅ (Fin.castLE hKN q)).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM q)).2.1 ∧
      signedRoots ∅ (Fin.castLE hKN q) = otherSignedRoots ∅ (Fin.castLE hKM q))
    (gap oldTail newTail : List (Fin m × Bool))
    (hGap : ¬∃ c : Fin m × Bool, gap = List.replicate gap.length c)
    (hOldRight : (signedOcc ∅ (Fin.castLE hKN (Fin.last K))).2.2 = gap ++ oldTail)
    (hNewRight : (otherSignedOcc ∅ (Fin.castLE hKM (Fin.last K))).2.2 = gap ++ newTail) :
    ∀ T : Finset (Fin (K + 1)), ∃ Q : List (Fin m × Bool),
      (words (T.image (Fin.castLE hKN))).toWord = Q ++ oldTail ∧
      (otherWords (T.image (Fin.castLE hKM))).toWord = Q ++ newTail ∧
      ∀ q : Fin (K + 1),
        (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).1 =
          (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).1 ∧
        (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).2.1 =
          (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).2.1 ∧
        signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN q) =
          otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM q) := by
  intro T
  obtain ⟨Q, hWord, hOtherWord, _hEnd, hMarks⟩ :=
    rank_two_signed_complete_prefix_cubes_with_last_end h hother hupper hm hn hbound hprev
      hKN hKM hinitial gap oldTail newTail hGap hOldRight hNewRight T
  exact ⟨Q, hWord, hOtherWord, hMarks⟩

end RankTwoCompletePrefixCube

private theorem original_cost_le_of_bounded_source
    {m n d K : ℕ} {A a : FreeGroup (Fin m)}
    {L u R : List (Fin m × Bool)} {bound value : ℚ}
    (hbound : 491 ≤ n) (hsmall : ¬HasLargeRankPower n 2 bound A)
    (hmax : IsMaximalRankOccurrence n 2 A L u R)
    (hrel : a ^ n ∈ relators n 2)
    (hperiod : u <+: (List.replicate K a.toWord).flatten)
    (hlen : a.toWord.length = d) (hd : 0 < d)
    (hrow : (u.length : ℚ) / (d : ℚ) = value) : value ≤ bound := by
  rw [← hrow]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
  have hlength := hmax.length_le_of_not_hasLargeRankPower n 2 (by omega) (by omega)
    bound A L u R a hrel K hperiod hsmall
  simpa only [hlen] using hlength

private theorem no_strict_internal_large_rank_two_mark
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (W a : FreeGroup (Fin m)) (outsideLeft v outsideRight L u R : List (Fin m × Bool))
    (hword : W.toWord = outsideLeft ++ v ++ outsideRight)
    (hmax : IsMaximalRankOccurrence n 2 W L u R)
    (hrel : a ^ n ∈ relators n 2) (K : ℕ)
    (hperiod : u <+: (List.replicate K a.toWord).flatten)
    (hlarge : 78 * a.toWord.length ≤ u.length)
    (hsmall : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n 2 (FreeGroup.mk v) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ J : ℕ, c ^ n ∈ relators n 2 ∧
        uᵢ <+: (List.replicate J c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length)) :
    ¬(outsideLeft.length < L.length ∧ L.length + u.length < outsideLeft.length + v.length) := by
  intro hinside
  have hv : v <:+: W.toWord := ⟨outsideLeft, outsideRight, hword.symm⟩
  have hred : FreeGroup.IsReduced v := FreeGroup.isReduced_toWord.infix hv
  have hvword : (FreeGroup.mk v).toWord = [] ++ v ++ [] := by
    rw [FreeGroup.toWord_mk, hred.reduce_eq]
    simp only [List.nil_append, List.append_nil]
  obtain ⟨P, Q, _, hP, hQ, _, _, hlocal⟩ := hmax.in_common_middle
    m n hm hn hbound 2 hprev W (FreeGroup.mk v) L u R outsideLeft outsideRight [] [] v
      hword hvword hinside.1 hinside.2
  apply hsmall
  exact ⟨P, u, Q, hP, hQ, by simpa only [List.nil_append, List.append_nil] using hlocal,
    a, K, hrel, hperiod, hlarge⟩

private theorem prepared_rank_two_mark_lengths
    {m n N : ℕ} {A : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool} {corners : Fin N → Bool → Finset (Fin N)}
    (hData : RankWinnerComparisonDataHypotheses m n 2 N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hbound : 491 ≤ n) (hsmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) A)
    (T : Finset (Fin N)) (j : Fin N) (hj : j ∈ T) :
    47 * (signedRoots T j).toWord.length ≤ (signedOcc T j).2.1.length ∧
      ((∀ k ∈ T, j ≤ k) → 78 * (signedRoots T j).toWord.length < (signedOcc T j).2.1.length) := by
  have hj0 : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hstage := hData.family.stage ∅
  have hmark := (hData.signed.side ∅ j).unprocessed (Finset.notMem_empty j)
  have hrow := hData.tables.represents j false ∅ false false (Finset.empty_subset _)
    (by intro i hi; simp) (by intro i hi; simp)
  change ((signedOcc ∅ j).2.1.length : ℚ) / (lengths j : ℚ) = cost j false false false at hrow
  rw [hmark.1] at hrow
  have hmax := hstage.maximal j hj0
  rw [hData.family.source] at hmax
  obtain ⟨K, hperiod⟩ := hstage.fractional j hj0
  have hcost := original_cost_le_of_bounded_source hbound hsmall hmax
    (hstage.relator j hj0) hperiod (hstage.period_length j hj0) (hData.tables.period_pos j) hrow
  rw [(hData.signed.side T j).period_length]
  have hn495 := (Nat.le_add_right 491 0).trans hbound
  exact ⟨(prepared_processed_length_gt_fortyseven hData.tables hn495 j hcost T hj).le,
    prepared_first_processed_length_gt_seventyeight hData.signed hData.tables hn495 j hcost T hj⟩

private theorem selected_rank_two_face_open_gap_after_overlap
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (B targetRoot e₁ e₂ e₃ : FreeGroup (Fin m))
    (outputPrefix middle tail targetSuffix R ownLeft ownBody newLeft newBody G : List
        (Fin m × Bool))
    (c d : Fin m × Bool) (S T : ℕ)
    (h₂ : e₂.toWord = List.replicate T d)
    (hOutput : B.toWord = outputPrefix ++ middle ++ e₃.toWord ++ tail)
    (hCut : e₂.toWord ++ tail = targetSuffix ++ R)
    (hRel : targetRoot ^ n ∈ relators n 2) (J : ℕ)
    (hPeriod : targetSuffix <+: (List.replicate J targetRoot.toWord).flatten)
    (hLong : targetRoot.toWord.length ≤ targetSuffix.length)
    (hNew : IsMaximalRankOccurrence n 2 B newLeft newBody R)
    (hGap : newLeft = ownLeft ++ ownBody ++ G)
    (hEndpoint :
      (e₃.toWord = e₁.toWord ++ e₂.toWord ∧
        ownLeft.length + ownBody.length = outputPrefix.length + middle.length + e₁.toWord.length) ∨
      (c = d ∧ n / 2 < S + T ∧ 0 < n - S - T ∧
        e₃.toWord = List.replicate (n - S - T) (c.1, !c.2) ∧
        ownLeft.length + ownBody.length = outputPrefix.length + middle.length)) :
    ∃ letter : Fin m × Bool, G = List.replicate G.length letter := by
  have hStart := target_start_before_output_cap_end_of_consumed_constant_gap hm hn hbound hprev
    B targetRoot [] targetSuffix R e₂.toWord tail (outputPrefix ++ middle) e₃.toWord newLeft newBody
    hRel J hPeriod hLong ⟨d, T, h₂⟩
    (by simpa only [List.nil_append] using hCut)
    (by simpa only [List.append_assoc] using hOutput) hNew (by simp only [List.length_nil]; omega)
  simp only [List.length_append] at hStart
  have hGapWord : B.toWord = (ownLeft ++ ownBody) ++ G ++ (newBody ++ R) := by
    simpa only [hGap, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n 2 B newLeft newBody R).mp hNew).2.1
  have hGapLength := congrArg List.length hGap
  simp only [List.length_append] at hGapLength
  rcases hEndpoint with ⟨hUnchanged, hEnd⟩ | ⟨_, _, _, hChanged, hEnd⟩
  · have hCapLength := congrArg List.length hUnchanged
    simp only [List.length_append] at hCapLength
    have hSub : G <:+: e₂.toWord := isInfix_of_literal_interval_containment B.toWord
      (ownLeft ++ ownBody) G (newBody ++ R)
      (outputPrefix ++ middle ++ e₁.toWord) e₂.toWord tail hGapWord
      (by simpa only [hUnchanged, List.append_assoc] using hOutput)
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    exact ⟨d, eq_replicate_of_infix_constant_run (by simpa only [h₂] using hSub)⟩
  · have hSub : G <:+: e₃.toWord := isInfix_of_literal_interval_containment B.toWord
      (ownLeft ++ ownBody) G (newBody ++ R)
      (outputPrefix ++ middle) e₃.toWord tail hGapWord
      (by simpa only [List.append_assoc] using hOutput)
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    exact ⟨(c.1, !c.2), eq_replicate_of_infix_constant_run (by simpa only [hChanged] using hSub)⟩

private theorem actual_rank_two_signed_face_constant_gap
    {m n N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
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
    (hCert : RankCertificationFamilyHypotheses m n 2 N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n 2 N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hCover : i ⋖ j)
    (hTargetLong : 47 * (signedRoots T j).toWord.length ≤ (signedOcc T j).2.1.length)
    (hOldGaps : ∀ M : List (Fin m × Bool),
      (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M →
      ∃ letter : Fin m × Bool, M = List.replicate M.length letter)
    (G : List (Fin m × Bool))
    (hNewGap : (signedOcc (insert i T) j).1 =
      (signedOcc (insert i T) i).1 ++ (signedOcc (insert i T) i).2.1 ++ G) :
    ∃ letter : Fin m × Bool, G = List.replicate G.length letter := by
  classical
  have hij := hCover.lt
  have hcores : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  have hiActive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
  have hStage := hCert.stage T
  have hUnprocessed := (hSigned.side T i).unprocessed hi
  obtain ⟨K, hperiod⟩ := hStage.fractional i hiActive
  have hlow := hStage.sixteen_periods hiActive
  have hhigh := hStage.upper_le_n_sub_fortysix hiActive
  have hOld := hSigned.processed_diagram (insert i T) i (Finset.mem_insert_self i T)
  have hOld' : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n 2 (familyOcc T i).1
        ((familyRoots T i ^ n)⁻¹ * FreeGroup.mk (familyOcc T i).2.1).toWord
        (words (insert i T)) p d₁ d₂ d₃ e (signedRoots (insert i T) i) middle tail
        (signedOcc (insert i T) i) (familyRoots T i).toWord.length := by
    simpa only [Finset.erase_insert hi, hStage.period_length i hiActive]
      using hOld
  obtain ⟨P, Q, d₁, d₂, d₃, e₁, e₂, e₃, middle, hR, hFresh, hMiddleLong, _, hESelected⟩ :=
    exists_actual_selected_rank_two_face_diagram hm hn hbound hprev (words T) (words (insert i T))
      (familyRoots T i) (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2
      hStage.canonical (hStage.relator i hiActive) (hStage.maximal i hiActive) K hperiod hlow hhigh
      (hCert.face T i hiActive).2.1 (signedOcc (insert i T) i) (signedRoots (insert i T) i) hOld'
  obtain ⟨H, J, p, q, X, hH, hJ, hTuple⟩ := hESelected
  have hReal := ((hprev 1 le_rfl).triangle H hH J hJ).1
  rw [hTuple] at hReal
  have hShape := rankOne_selected_correction_shape (by omega : 0 < m) hn
    (hprev 1 le_rfl) H J p q X e₁ e₂ e₃ hH hJ hTuple
  obtain ⟨c, S, h₁⟩ := hShape.left
  obtain ⟨d, U, h₂⟩ := hShape.right
  have hSourceOwn := ((isMaximalRankOccurrence_iff n 2 (words T)
    (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2).mp (hStage.maximal i hiActive)).2.1
  have hSourceTarget := ((isMaximalRankOccurrence_iff n 2 (words T)
    (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2).mp (hSigned.side T j).maximal).2.1
  have hSourceForEndpoint : (words T).toWord = (familyOcc T i).1 ++ (familyOcc T i).2.1 ++
      e₂.toWord ++ Q.toWord := by
    simpa only [hR, List.append_assoc] using hSourceOwn
  have hOutput : (words (insert i T)).toWord = (P.toWord ++ d₃.toWord) ++ middle ++ e₃.toWord ++
      Q.toWord := by
    simpa only [List.append_assoc] using hFresh.word
  have hapos : 0 < (familyRoots T i).toWord.length := List.length_pos_iff.mpr (fun hz =>
    (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) (familyRoots T i)
      (hStage.relator i hiActive)).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have huNe : (familyOcc T i).2.1 ≠ [] := by
    intro hz
    rw [hz, List.length_nil] at hlow
    omega
  have huFull : (familyOcc T i).2.1 <+: (List.replicate n (familyRoots T i).toWord).flatten :=
    prefix_replicate_of_prefix_length_le (familyRoots T i).toWord (familyOcc T i).2.1 K n hperiod
      (hhigh.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46)))
  obtain ⟨I, hOwnPeriod⟩ := hFresh.fractional
  have hEndpoint := selected_rank_two_face_complement_right_endpoint hn hbound
    (words T) (words (insert i T)) (familyRoots T i)
    ((familyRoots T i ^ n)⁻¹ * FreeGroup.mk (familyOcc T i).2.1)
    H J p q X e₁ e₂ e₃ (signedRoots (insert i T) i) (hStage.relator i hiActive) hH hJ hReal c d S
        U h₁ h₂
    (familyOcc T i).1 (familyOcc T i).2.1 Q.toWord d₂.toWord (P.toWord ++ d₃.toWord) middle
    (signedOcc (insert i T) i).1 (signedOcc (insert i T) i).2.1 (signedOcc (insert i T) i).2.2
    hSourceForEndpoint huFull huNe rfl hFresh.raw hOutput
    (by omega) hFresh.maximal hFresh.relator I hOwnPeriod hFresh.period_length
    (by simpa only [List.length_append] using hFresh.contains_start)
    (by simpa only [List.length_append] using hFresh.contains_end)
  have hRight := ((hSigned.face T i hi j (ne_of_gt hij)).after_context hij).1
  have hTargetNew : IsMaximalRankOccurrence n 2 (words (insert i T))
      (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1 (signedOcc T j).2.2 := by
    simpa only [hRight] using (hSigned.side (insert i T) j).maximal
  obtain ⟨targetK, hTargetPeriod⟩ := (hSigned.side T j).fractional
  have hOwnPrefix : (familyOcc T i).1 ++ (familyOcc T i).2.1 <+: (words T).toWord :=
    ⟨(familyOcc T i).2.2, hSourceOwn.symm⟩
  have hTargetPrefix : (signedOcc T j).1 <+: (words T).toWord :=
    ⟨(signedOcc T j).2.1 ++ (signedOcc T j).2.2, by
      simpa only [List.append_assoc] using hSourceTarget.symm⟩
  by_cases hDisjoint : (familyOcc T i).1.length + (familyOcc T i).2.1.length ≤ (signedOcc T
      j).1.length
  · obtain ⟨M, hM⟩ := List.prefix_of_prefix_length_le hOwnPrefix hTargetPrefix
      (by simpa only [List.length_append] using hDisjoint)
    have hOldGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M := by
      simpa only [hUnprocessed.1, List.append_assoc] using hM.symm
    obtain ⟨letter, hMono⟩ := hOldGaps M hOldGap
    have hContext : (familyOcc T i).2.2 = M ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
      apply List.append_cancel_left (as := (familyOcc T i).1 ++ (familyOcc T i).2.1)
      simpa only [← hM, List.append_assoc] using hSourceOwn.symm.trans hSourceTarget
    have hTargetSource : IsMaximalRankOccurrence n 2 (words T)
        (((familyOcc T i).1 ++ (familyOcc T i).2.1) ++ M)
        (signedOcc T j).2.1 (signedOcc T j).2.2 := by
      simpa only [← hM] using (hSigned.side T j).maximal
    have hcyc := (root_properties_of_pow_mem_relators n 2 (by omega) (by omega)
      (familyRoots T i) (hStage.relator i hiActive)).2
    have hRawPrefix := (complement_prefix_and_length (familyRoots T i) hcyc n
      (familyOcc T i).2.1 K hperiod
      (hhigh.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46)))
      ((familyRoots T i ^ n)⁻¹ * FreeGroup.mk (familyOcc T i).2.1) rfl).1
    have hRawSub : middle ++ e₁.toWord <:+:
        ((familyRoots T i ^ n)⁻¹ * FreeGroup.mk (familyOcc T i).2.1).toWord :=
      ⟨d₂.toWord, [], by simpa only [List.append_nil, List.append_assoc] using hFresh.raw.symm⟩
    have hRawPeriod : List.HasPeriod (middle ++ e₁.toWord) (signedRoots (insert i T)
        i).toWord.length := by
      rw [hFresh.period_length]
      simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using
        (hasPeriod_flatten_replicate ((familyRoots T i)⁻¹).toWord n).infix (hRawSub.trans
            hRawPrefix.isInfix)
    obtain ⟨newLetter, hNewMono, _⟩ := selected_rank_two_face_preserves_constant_gap
      hm hn hbound hcores (words T) (words (insert i T)) H J p q X e₁ e₂ e₃
      (signedRoots (insert i T) i) (signedRoots T j) hH hJ hReal ⟨c, S, h₁⟩ ⟨d, U, h₂⟩
      ((familyOcc T i).1 ++ (familyOcc T i).2.1) M (signedOcc T j).2.1 (signedOcc T j).2.2
      (P.toWord ++ d₃.toWord) middle Q.toWord
      (signedOcc (insert i T) i).1 (signedOcc (insert i T) i).2.1 (signedOcc (insert i T) i).2.2
      (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1 G letter hMono hTargetSource
      (hSigned.side T j).relator targetK hTargetPeriod (by omega) (hR.symm.trans hContext) hOutput
      hFresh.maximal hFresh.relator I hOwnPeriod hRawPeriod
      (by rw [hFresh.period_length]; omega)
      (by simpa only [List.length_append] using hFresh.contains_start)
      (by simpa only [List.length_append] using hFresh.contains_end) hTargetNew hNewGap
    exact ⟨newLetter, hNewMono⟩
  · have hStart : (familyOcc T i).1.length < (signedOcc T j).1.length := by
      simpa only [hUnprocessed.1] using hSigned.ordered T hij
    have hTargetMax := (hSigned.side T j).maximal
    have hEndOrder := (show IsMaximalRankOccurrence _ _ _ _ _ _ from hStage.maximal i
        hiActive).end_lt_of_start_lt (words T)
      (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2 hTargetMax hStart
    have hOverlap := ((show IsMaximalRankOccurrence _ _ _ _ _ _ from hStage.maximal i
        hiActive).end_le_start_add_sixteen m n hm hn hbound 2
      (by omega) hcores (words T)
      (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2 hTargetMax
      (familyRoots T i) (signedRoots T j) (hStage.relator i hiActive) (hSigned.side T j).relator
      K targetK hperiod hTargetPeriod hStart).2
    obtain ⟨head, hHead⟩ := List.prefix_of_prefix_length_le hTargetPrefix hOwnPrefix
      (by simp only [List.length_append]; omega)
    have hSourceLength := congrArg List.length (hSourceOwn.symm.trans hSourceTarget)
    simp only [List.length_append] at hSourceLength
    have hOwnRight : (familyOcc T i).2.2 <:+ (words T).toWord :=
      ⟨(familyOcc T i).1 ++ (familyOcc T i).2.1, hSourceOwn.symm⟩
    have hTargetRight : (signedOcc T j).2.2 <:+ (words T).toWord :=
      ⟨(signedOcc T j).1 ++ (signedOcc T j).2.1, hSourceTarget.symm⟩
    obtain ⟨z, hz⟩ := List.suffix_of_suffix_length_le hTargetRight hOwnRight (by omega)
    have hRightCut : (familyOcc T i).2.2 = z ++ (signedOcc T j).2.2 := hz.symm
    have hBodyCut : (signedOcc T j).2.1 = head ++ z := by
      apply List.append_cancel_right (bs := (signedOcc T j).2.2)
      apply List.append_cancel_left (as := (signedOcc T j).1)
      simpa only [← hHead, hRightCut, List.append_assoc] using hSourceTarget.symm.trans hSourceOwn
    have hHeadLength := congrArg List.length hHead
    have hBodyLength := congrArg List.length hBodyCut
    simp only [List.length_append] at hHeadLength hBodyLength
    have hzLong : (signedRoots T j).toWord.length ≤ z.length := by omega
    have hzSub : z <:+: (signedOcc T j).2.1 :=
      ⟨head, [], by simpa only [List.append_nil] using hBodyCut.symm⟩
    obtain ⟨aligned, alignedK, hAligned, hAlignedLength, hAlignedPeriod⟩ :=
      exists_aligned_rank_period m n hm hn hbound 2 (by omega) hcores
        (signedRoots T j) (hSigned.side T j).relator z targetK (hzSub.trans hTargetPeriod.isInfix)
    exact selected_rank_two_face_open_gap_after_overlap hm hn hbound hcores
      (words (insert i T)) aligned e₁ e₂ e₃ (P.toWord ++ d₃.toWord) middle Q.toWord z
      (signedOcc T j).2.2 (signedOcc (insert i T) i).1 (signedOcc (insert i T) i).2.1
      (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1 G c d S U h₂ hOutput
      (hR.symm.trans hRightCut) hAligned alignedK hAlignedPeriod
      (by simpa only [hAlignedLength] using hzLong) hTargetNew hNewGap hEndpoint

private theorem actual_rank_two_signed_face_constant_gap_left
    {m n N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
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
    (hCert : RankCertificationFamilyHypotheses m n 2 N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n 2 N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (i j : Fin N) (hj : j ∉ T) (hCover : i ⋖ j)
    (hTargetLong : 47 * (signedRoots T i).toWord.length ≤ (signedOcc T i).2.1.length)
    (hOldGaps : ∀ M : List (Fin m × Bool),
      (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M →
      ∃ letter : Fin m × Bool, M = List.replicate M.length letter)
    (G : List (Fin m × Bool))
    (hNewGap : (signedOcc (insert j T) j).1 =
      (signedOcc (insert j T) i).1 ++ (signedOcc (insert j T) i).2.1 ++ G) :
    ∃ letter : Fin m × Bool, G = List.replicate G.length letter := by
  classical
  have hcores : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  have hCertInv := rank_certification_family_inv hm hn hbound (by omega : 0 < 2) hcores hCert
  have hSignedInv := rank_certification_signed_family_inv hm hn hbound (by omega : 0 < 2) hcores
      hCert hSigned
  have hMirror (U : Finset (Fin N)) : (U.image Fin.rev).image Fin.rev = U := by
    rw [Finset.image_image]
    simp only [Function.comp_def, Fin.rev_rev, Finset.image_id']
  have hjInv : j.rev ∉ T.image Fin.rev := by
    intro hmem
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hmem
    exact hj (Fin.rev_injective hkj ▸ hk)
  have hCoverInv : j.rev ⋖ i.rev := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hCover)
    change i.val + 1 = j.val at hstep
    change N - (j.val + 1) + 1 = N - (i.val + 1)
    have hiBound := i.isLt
    have hjBound := j.isLt
    omega
  have hInvPeriod := (hSignedInv.side (T.image Fin.rev) i.rev).period_length
  dsimp only at hInvPeriod
  simp only [hMirror, Fin.rev_rev] at hInvPeriod
  have hInvLength : ((FreeGroup.mk (signedOcc T i).2.1)⁻¹ * (signedRoots T i)⁻¹ *
      FreeGroup.mk (signedOcc T i).2.1).toWord.length = (signedRoots T i).toWord.length :=
    hInvPeriod.trans (hSigned.side T i).period_length.symm
  have hTailGap (U : Finset (Fin N)) (M : List (Fin m × Bool))
      (hGap : (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ M) :
      (signedOcc U i).2.2 = M ++ (signedOcc U j).2.1 ++ (signedOcc U j).2.2 := by
    have hWordI := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (hSigned.side U i).maximal).2.1
    have hWordJ := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (hSigned.side U j).maximal).2.1
    apply List.append_cancel_left (as := (signedOcc U i).1 ++ (signedOcc U i).2.1)
    simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
  have hNewGapInv : FreeGroup.invRev (signedOcc (insert j T) i).2.2 =
      FreeGroup.invRev (signedOcc (insert j T) j).2.2 ++
        FreeGroup.invRev (signedOcc (insert j T) j).2.1 ++ FreeGroup.invRev G := by
    simpa only [FreeGroup.invRev_append, List.append_assoc] using
      congrArg FreeGroup.invRev (hTailGap (insert j T) G hNewGap)
  have hInv := actual_rank_two_signed_face_constant_gap hm hn hbound hprev hCertInv hSignedInv
    (T.image Fin.rev) j.rev i.rev hjInv hCoverInv
    (by simpa only [hMirror, Fin.rev_rev, FreeGroup.invRev_length, hInvLength] using hTargetLong)
    (by
      intro M hGapInv
      dsimp only at hGapInv
      simp only [hMirror, Fin.rev_rev] at hGapInv
      have hContext := congrArg FreeGroup.invRev hGapInv
      simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc] at hContext
      have hWordI := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (hSigned.side T i).maximal).2.1
      have hWordJ := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (hSigned.side T j).maximal).2.1
      have hOldGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++
          FreeGroup.invRev M := by
        apply List.append_cancel_right (bs := (signedOcc T j).2.1 ++ (signedOcc T j).2.2)
        simpa only [hContext, List.append_assoc] using hWordJ.symm.trans hWordI
      obtain ⟨letter, hMono⟩ := hOldGaps (FreeGroup.invRev M) hOldGap
      refine ⟨(letter.1, !letter.2), ?_⟩
      have hMonoInv := congrArg FreeGroup.invRev hMono
      rw [FreeGroup.invRev_invRev, FreeGroup.invRev_length] at hMonoInv
      simpa only [FreeGroup.invRev, List.map_replicate, List.reverse_replicate] using hMonoInv)
    (FreeGroup.invRev G)
    (by simpa only [Finset.image_insert, hMirror, Fin.rev_rev] using hNewGapInv)
  obtain ⟨letter, hMonoInv⟩ := hInv
  refine ⟨(letter.1, !letter.2), ?_⟩
  have hMono := congrArg FreeGroup.invRev hMonoInv
  rw [FreeGroup.invRev_invRev, FreeGroup.invRev_length] at hMono
  simpa only [FreeGroup.invRev, List.map_replicate, List.reverse_replicate] using hMono

private theorem selected_rank_two_face_preserves_cropped_middle_gap
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (A B targetRoot e₁ e₂ e₃ : FreeGroup (Fin m))
    (sourcePrefix M z R outputPrefix middle tail ownLeft ownBody newLeft newBody G
      P Z S Q : List (Fin m × Bool))
    (c d leftLetter rightLetter : Fin m × Bool) (a b : ℕ)
    (h₂ : e₂.toWord = List.replicate b d) (ha : a ≤ n / 2)
    (hM : M = P ++ Z ++ S)
    (hP : P = List.replicate P.length leftLetter)
    (hS : S = List.replicate S.length rightLetter) (hZ : Z <:+: Q)
    (hSource : IsMaximalRankOccurrence n 2 A (sourcePrefix ++ M) z R)
    (hRel : targetRoot ^ n ∈ relators n 2) (J : ℕ)
    (hPeriod : z <+: (List.replicate J targetRoot.toWord).flatten)
    (hLong : targetRoot.toWord.length ≤ z.length)
    (hCut : e₂.toWord ++ tail = M ++ z ++ R)
    (hOutput : B.toWord = outputPrefix ++ middle ++ e₃.toWord ++ tail)
    (hNew : IsMaximalRankOccurrence n 2 B newLeft newBody R)
    (hGap : newLeft = ownLeft ++ ownBody ++ G)
    (hEndpoint :
      (e₃.toWord = e₁.toWord ++ e₂.toWord ∧
        ownLeft.length + ownBody.length = outputPrefix.length + middle.length + e₁.toWord.length) ∨
      (c = d ∧ n / 2 < a + b ∧ 0 < n - a - b ∧
        e₃.toWord = List.replicate (n - a - b) (c.1, !c.2) ∧
        ownLeft.length + ownBody.length = outputPrefix.length + middle.length)) :
    ∃ P' Z' S' : List (Fin m × Bool), G = P' ++ Z' ++ S' ∧
      (∃ letter : Fin m × Bool, P' = List.replicate P'.length letter) ∧
      Z' <:+: Q ∧ (∃ letter : Fin m × Bool, S' = List.replicate S'.length letter) := by
  have hNewWord := ((isMaximalRankOccurrence_iff n 2 B newLeft newBody R).mp hNew).2.1
  have hGapWord : B.toWord = (ownLeft ++ ownBody) ++ G ++ (newBody ++ R) := by
    simpa only [hGap, List.append_assoc] using hNewWord
  by_cases hConsumed : M.length ≤ e₂.toWord.length
  · have hNewStart := target_start_before_output_cap_end_of_consumed_constant_gap hm hn hbound hprev
      B targetRoot M z R e₂.toWord tail (outputPrefix ++ middle) e₃.toWord newLeft newBody
      hRel J hPeriod hLong ⟨d, b, h₂⟩ hCut
      (by simpa only [List.append_assoc] using hOutput) hNew hConsumed
    simp only [List.length_append] at hNewStart
    have hGapLength := congrArg List.length hGap
    simp only [List.length_append] at hGapLength
    have hConstant : ∃ letter : Fin m × Bool, G = List.replicate G.length letter := by
      rcases hEndpoint with ⟨hUnchanged, hEnd⟩ | ⟨_, _, _, hChanged, hEnd⟩
      · have hCapLength := congrArg List.length hUnchanged
        simp only [List.length_append] at hCapLength
        have hSub : G <:+: e₂.toWord := isInfix_of_literal_interval_containment B.toWord
          (ownLeft ++ ownBody) G (newBody ++ R)
          (outputPrefix ++ middle ++ e₁.toWord) e₂.toWord tail hGapWord
          (by simpa only [hUnchanged, List.append_assoc] using hOutput)
          (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
        exact ⟨d, eq_replicate_of_infix_constant_run (by simpa only [h₂] using hSub)⟩
      · have hSub : G <:+: e₃.toWord := isInfix_of_literal_interval_containment B.toWord
          (ownLeft ++ ownBody) G (newBody ++ R)
          (outputPrefix ++ middle) e₃.toWord tail hGapWord
          (by simpa only [List.append_assoc] using hOutput)
          (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
        exact ⟨(c.1, !c.2), eq_replicate_of_infix_constant_run (by simpa only [hChanged] using
            hSub)⟩
    obtain ⟨letter, hConstant⟩ := hConstant
    exact ⟨G, [], [], by simp only [List.append_nil], ⟨letter, hConstant⟩,
      List.nil_infix, ⟨letter, rfl⟩⟩
  · have hIncoming : e₂.toWord <+: M ++ z ++ R := ⟨tail, hCut⟩
    have hMPrefix : M <+: M ++ z ++ R := ⟨z ++ R, by simp only [List.append_assoc]⟩
    obtain ⟨rest, hRest⟩ := List.prefix_of_prefix_length_le hIncoming hMPrefix (by omega)
    have hRestLength := congrArg List.length hRest
    simp only [List.length_append] at hRestLength
    have hTail : tail = rest ++ z ++ R := by
      apply List.append_cancel_left (as := e₂.toWord)
      simpa only [← hRest, List.append_assoc] using hCut
    have hSourceWord : A.toWord = sourcePrefix ++ M ++ z ++ R :=
      ((isMaximalRankOccurrence_iff n 2 A (sourcePrefix ++ M) z R).mp hSource).2.1
    have hSameBody : newBody = z := by
      by_contra hChanged
      have hExposed := gap_prefix_correction_of_changed_right_occurrence m n hm hn hbound 2 hprev
        A B e₂ sourcePrefix (outputPrefix ++ middle ++ e₃.toWord) M z R tail newLeft newBody
        hSourceWord (by simpa only [List.append_assoc] using hOutput) hCut hSource hNew hChanged
      have hLength := hExposed.length_le
      omega
    have hNewLeft : newLeft = (outputPrefix ++ middle ++ e₃.toWord) ++ rest := by
      apply List.append_cancel_right (bs := z ++ R)
      simpa only [hSameBody, hTail, List.append_assoc] using hNewWord.symm.trans hOutput
    have hOwnPrefix : ownLeft ++ ownBody <+: B.toWord :=
      ⟨G ++ newBody ++ R, by simpa only [List.append_assoc] using hGapWord.symm⟩
    rcases hEndpoint with ⟨hUnchanged, hEnd⟩ | ⟨hcd, hOverflow, hPositive, hChanged, hEnd⟩
    · have hRawPrefix : outputPrefix ++ middle ++ e₁.toWord <+: B.toWord :=
        ⟨e₂.toWord ++ tail, by simpa only [hUnchanged, List.append_assoc] using hOutput.symm⟩
      have hEndLength : (ownLeft ++ ownBody).length =
          (outputPrefix ++ middle ++ e₁.toWord).length := by
        simpa only [List.length_append] using hEnd
      have hOwnWord := (List.prefix_of_prefix_length_le hOwnPrefix hRawPrefix
          hEndLength.le).eq_of_length
        hEndLength
      have hSameGap : G = M := by
        apply List.append_cancel_left (as := outputPrefix ++ middle ++ e₁.toWord)
        simpa only [hOwnWord, hUnchanged, ← hRest, List.append_assoc] using hGap.symm.trans hNewLeft
      exact ⟨P, Z, S, hSameGap.trans hM, ⟨leftLetter, hP⟩, hZ, ⟨rightLetter, hS⟩⟩
    · have hMiddlePrefix : outputPrefix ++ middle <+: B.toWord :=
        ⟨e₃.toWord ++ tail, by simpa only [List.append_assoc] using hOutput.symm⟩
      have hEndLength : (ownLeft ++ ownBody).length = (outputPrefix ++ middle).length := by
        simpa only [List.length_append] using hEnd
      have hOwnWord := (List.prefix_of_prefix_length_le hOwnPrefix hMiddlePrefix
          hEndLength.le).eq_of_length
        hEndLength
      have hNewGap : G = e₃.toWord ++ rest := by
        apply List.append_cancel_left (as := outputPrefix ++ middle)
        simpa only [hOwnWord, List.append_assoc] using hGap.symm.trans hNewLeft
      have hRemovedLength : P.length ≤ e₂.toWord.length := by
        by_contra hShort
        have hIncomingP : e₂.toWord <+: P := List.prefix_of_prefix_length_le
          (show e₂.toWord <+: M from ⟨rest, hRest⟩)
          (show P <+: M from ⟨Z ++ S, by simpa only [List.append_assoc] using hM.symm⟩)
          (by omega)
        obtain ⟨Ptail, hPtail⟩ := hIncomingP
        have hPtailLength := congrArg List.length hPtail
        simp only [List.length_append] at hPtailLength
        have hPtailPositive : 0 < Ptail.length := by omega
        have hb : 0 < b := by omega
        have hd : d = leftLetter := by
          have hdMem : d ∈ e₂.toWord := by rw [h₂]; exact List.mem_replicate.mpr ⟨by omega, rfl⟩
          have hMem : d ∈ P := by
            rw [← hPtail]
            exact List.mem_append.mpr (Or.inl hdMem)
          rw [hP] at hMem
          exact List.eq_of_mem_replicate hMem
        have hc : c = leftLetter := hcd.trans hd
        have hPtailConstant : Ptail = List.replicate Ptail.length leftLetter :=
          eq_replicate_of_infix_constant_run (by
            rw [← hP]
            exact (show Ptail <:+ P from ⟨e₂.toWord, hPtail⟩).isInfix)
        have hRestWord : rest = Ptail ++ Z ++ S := by
          apply List.append_cancel_left (as := e₂.toWord)
          simpa only [← hPtail, List.append_assoc] using hRest.trans hM
        have hOpposite : B.toWord = (outputPrefix ++ middle) ++
            List.replicate (n - a - b) (leftLetter.1, !leftLetter.2) ++
            List.replicate Ptail.length leftLetter ++ (Z ++ S ++ z ++ R) := by
          have hOutput' := hOutput
          rw [hChanged, hc, hTail, hRestWord, hPtailConstant] at hOutput'
          simpa only [List.append_assoc] using hOutput'
        have hZero := retained_constant_run_empty_before_opposite_output B
          (outputPrefix ++ middle) (Z ++ S ++ z ++ R) (leftLetter.1, !leftLetter.2)
          (n - a - b) Ptail.length hPtailPositive
          (by simpa only [Bool.not_not, List.append_assoc] using hOpposite)
        omega
      have hRestSuffix : rest <:+ Z ++ S := List.suffix_of_suffix_length_le
        (show rest <:+ M from ⟨e₂.toWord, hRest⟩)
        (show Z ++ S <:+ M from ⟨P, by simpa only [List.append_assoc] using hM.symm⟩)
        (by
          have hLength := congrArg List.length hM
          simp only [List.length_append] at hLength ⊢
          omega)
      obtain ⟨empty, Z', S', hParts, hEmpty, hZ', hS'⟩ := exists_infix_three_parts
        rest [] Z S (by simpa only [List.nil_append] using hRestSuffix.isInfix)
      have hEmptyWord : empty = [] := List.length_eq_zero_iff.mp (by
        have hLength := hEmpty.length_le
        simp only [List.length_nil] at hLength
        omega)
      refine ⟨e₃.toWord, Z', S', ?_, ⟨(c.1, !c.2), ?_⟩, hZ'.trans hZ, ⟨rightLetter, ?_⟩⟩
      · simpa only [hParts, hEmptyWord, List.nil_append, List.append_assoc] using hNewGap
      · rw [hChanged, List.length_replicate]
      · exact eq_replicate_of_infix_constant_run (by rw [← hS]; exact hS')

private theorem actual_rank_two_signed_face_cropped_middle_gap
    {m n N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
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
    (hCert : RankCertificationFamilyHypotheses m n 2 N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n 2 N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hij : i < j)
    (hTargetLong : 47 * (signedRoots T j).toWord.length ≤ (signedOcc T j).2.1.length)
    (preparedMiddle : List (Fin m × Bool))
    (hOldGaps : ∀ M : List (Fin m × Bool),
      (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M →
      ∃ P Z S : List (Fin m × Bool), M = P ++ Z ++ S ∧
        (∃ letter : Fin m × Bool, P = List.replicate P.length letter) ∧
        Z <:+: preparedMiddle ∧ (∃ letter : Fin m × Bool, S = List.replicate S.length letter))
    (G : List (Fin m × Bool))
    (hNewGap : (signedOcc (insert i T) j).1 =
      (signedOcc (insert i T) i).1 ++ (signedOcc (insert i T) i).2.1 ++ G) :
    ∃ P Z S : List (Fin m × Bool), G = P ++ Z ++ S ∧
      (∃ letter : Fin m × Bool, P = List.replicate P.length letter) ∧
      Z <:+: preparedMiddle ∧ (∃ letter : Fin m × Bool, S = List.replicate S.length letter) := by
  classical
  have hcores : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  have hiActive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
  have hStage := hCert.stage T
  have hUnprocessed := (hSigned.side T i).unprocessed hi
  obtain ⟨K, hperiod⟩ := hStage.fractional i hiActive
  have hlow := hStage.sixteen_periods hiActive
  have hhigh := hStage.upper_le_n_sub_fortysix hiActive
  have hOld := hSigned.processed_diagram (insert i T) i (Finset.mem_insert_self i T)
  have hOld' : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n 2 (familyOcc T i).1
        ((familyRoots T i ^ n)⁻¹ * FreeGroup.mk (familyOcc T i).2.1).toWord
        (words (insert i T)) p d₁ d₂ d₃ e (signedRoots (insert i T) i) middle tail
        (signedOcc (insert i T) i) (familyRoots T i).toWord.length := by
    simpa only [Finset.erase_insert hi, hStage.period_length i hiActive]
      using hOld
  obtain ⟨P, Q, d₁, d₂, d₃, e₁, e₂, e₃, middle, hR, hFresh, hMiddleLong, _, hESelected⟩ :=
    exists_actual_selected_rank_two_face_diagram hm hn hbound hprev (words T) (words (insert i T))
      (familyRoots T i) (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2
      hStage.canonical (hStage.relator i hiActive) (hStage.maximal i hiActive) K hperiod hlow hhigh
      (hCert.face T i hiActive).2.1 (signedOcc (insert i T) i) (signedRoots (insert i T) i) hOld'
  obtain ⟨H, J, p, q, X, hH, hJ, hTuple⟩ := hESelected
  have hReal := ((hprev 1 le_rfl).triangle H hH J hJ).1
  rw [hTuple] at hReal
  have hShape := rankOne_selected_correction_shape (by omega : 0 < m) hn
    (hprev 1 le_rfl) H J p q X e₁ e₂ e₃ hH hJ hTuple
  obtain ⟨c, S, h₁⟩ := hShape.left
  obtain ⟨d, U, h₂⟩ := hShape.right
  have hSourceOwn := ((isMaximalRankOccurrence_iff n 2 (words T)
    (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2).mp (hStage.maximal i hiActive)).2.1
  have hSourceTarget := ((isMaximalRankOccurrence_iff n 2 (words T)
    (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2).mp (hSigned.side T j).maximal).2.1
  have hSourceForEndpoint : (words T).toWord = (familyOcc T i).1 ++ (familyOcc T i).2.1 ++
      e₂.toWord ++ Q.toWord := by
    simpa only [hR, List.append_assoc] using hSourceOwn
  have hOutput : (words (insert i T)).toWord = (P.toWord ++ d₃.toWord) ++ middle ++ e₃.toWord ++
      Q.toWord := by
    simpa only [List.append_assoc] using hFresh.word
  have hapos : 0 < (familyRoots T i).toWord.length := List.length_pos_iff.mpr (fun hz =>
    (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) (familyRoots T i)
      (hStage.relator i hiActive)).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have huNe : (familyOcc T i).2.1 ≠ [] := by
    intro hz
    rw [hz, List.length_nil] at hlow
    omega
  have huFull : (familyOcc T i).2.1 <+: (List.replicate n (familyRoots T i).toWord).flatten :=
    prefix_replicate_of_prefix_length_le (familyRoots T i).toWord (familyOcc T i).2.1 K n hperiod
      (hhigh.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46)))
  obtain ⟨I, hOwnPeriod⟩ := hFresh.fractional
  have hEndpoint := selected_rank_two_face_complement_right_endpoint hn hbound
    (words T) (words (insert i T)) (familyRoots T i)
    ((familyRoots T i ^ n)⁻¹ * FreeGroup.mk (familyOcc T i).2.1)
    H J p q X e₁ e₂ e₃ (signedRoots (insert i T) i) (hStage.relator i hiActive) hH hJ hReal c d S
        U h₁ h₂
    (familyOcc T i).1 (familyOcc T i).2.1 Q.toWord d₂.toWord (P.toWord ++ d₃.toWord) middle
    (signedOcc (insert i T) i).1 (signedOcc (insert i T) i).2.1 (signedOcc (insert i T) i).2.2
    hSourceForEndpoint huFull huNe rfl hFresh.raw hOutput
    (by omega) hFresh.maximal hFresh.relator I hOwnPeriod hFresh.period_length
    (by simpa only [List.length_append] using hFresh.contains_start)
    (by simpa only [List.length_append] using hFresh.contains_end)
  have hRight := ((hSigned.face T i hi j (ne_of_gt hij)).after_context hij).1
  have hTargetNew : IsMaximalRankOccurrence n 2 (words (insert i T))
      (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1 (signedOcc T j).2.2 := by
    simpa only [hRight] using (hSigned.side (insert i T) j).maximal
  obtain ⟨targetK, hTargetPeriod⟩ := (hSigned.side T j).fractional
  have hOwnPrefix : (familyOcc T i).1 ++ (familyOcc T i).2.1 <+: (words T).toWord :=
    ⟨(familyOcc T i).2.2, hSourceOwn.symm⟩
  have hTargetPrefix : (signedOcc T j).1 <+: (words T).toWord :=
    ⟨(signedOcc T j).2.1 ++ (signedOcc T j).2.2, by
      simpa only [List.append_assoc] using hSourceTarget.symm⟩
  by_cases hDisjoint : (familyOcc T i).1.length + (familyOcc T i).2.1.length ≤ (signedOcc T
      j).1.length
  · obtain ⟨M, hM⟩ := List.prefix_of_prefix_length_le hOwnPrefix hTargetPrefix
      (by simpa only [List.length_append] using hDisjoint)
    have hOldGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M := by
      simpa only [hUnprocessed.1, List.append_assoc] using hM.symm
    obtain ⟨Pold, Zold, Sold, hMword, ⟨leftLetter, hPold⟩, hZold, ⟨rightLetter, hSold⟩⟩ :=
      hOldGaps M hOldGap
    have hContext : (familyOcc T i).2.2 = M ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
      apply List.append_cancel_left (as := (familyOcc T i).1 ++ (familyOcc T i).2.1)
      simpa only [← hM, List.append_assoc] using hSourceOwn.symm.trans hSourceTarget
    have hTargetSource : IsMaximalRankOccurrence n 2 (words T)
        (((familyOcc T i).1 ++ (familyOcc T i).2.1) ++ M)
        (signedOcc T j).2.1 (signedOcc T j).2.2 := by
      simpa only [← hM] using (hSigned.side T j).maximal
    have hE₁canonical : e₁ ∈ canonicalWords n 1 := by
      have hLeftInput := ((triangleRealizes_iff n 1 H J p q X e₁ e₂ e₃).mp hReal).2.1
      exact canonicalWords_one_subword n hn H e₁ hH ⟨p.toWord, X.toWord, hLeftInput.symm⟩
    have hSbound : S ≤ n / 2 := (canonicalWords_one_iff n hn e₁).mp hE₁canonical
      c.1 c.2 S (by rw [h₁])
    exact selected_rank_two_face_preserves_cropped_middle_gap hm hn hbound hcores
      (words T) (words (insert i T)) (signedRoots T j) e₁ e₂ e₃
      ((familyOcc T i).1 ++ (familyOcc T i).2.1) M (signedOcc T j).2.1 (signedOcc T j).2.2
      (P.toWord ++ d₃.toWord) middle Q.toWord
      (signedOcc (insert i T) i).1 (signedOcc (insert i T) i).2.1
      (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1 G
      Pold Zold Sold preparedMiddle c d leftLetter rightLetter S U h₂ hSbound hMword hPold hSold
          hZold
      hTargetSource (hSigned.side T j).relator targetK hTargetPeriod (by omega)
      (hR.symm.trans hContext) hOutput hTargetNew hNewGap hEndpoint
  · have hStart : (familyOcc T i).1.length < (signedOcc T j).1.length := by
      simpa only [hUnprocessed.1] using hSigned.ordered T hij
    have hTargetMax := (hSigned.side T j).maximal
    have hEndOrder := (show IsMaximalRankOccurrence _ _ _ _ _ _ from hStage.maximal i
        hiActive).end_lt_of_start_lt (words T)
      (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2 hTargetMax hStart
    have hOverlap := ((show IsMaximalRankOccurrence _ _ _ _ _ _ from hStage.maximal i
        hiActive).end_le_start_add_sixteen m n hm hn hbound 2
      (by omega) hcores (words T)
      (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2 hTargetMax
      (familyRoots T i) (signedRoots T j) (hStage.relator i hiActive) (hSigned.side T j).relator
      K targetK hperiod hTargetPeriod hStart).2
    obtain ⟨head, hHead⟩ := List.prefix_of_prefix_length_le hTargetPrefix hOwnPrefix
      (by simp only [List.length_append]; omega)
    have hSourceLength := congrArg List.length (hSourceOwn.symm.trans hSourceTarget)
    simp only [List.length_append] at hSourceLength
    have hOwnRight : (familyOcc T i).2.2 <:+ (words T).toWord :=
      ⟨(familyOcc T i).1 ++ (familyOcc T i).2.1, hSourceOwn.symm⟩
    have hTargetRight : (signedOcc T j).2.2 <:+ (words T).toWord :=
      ⟨(signedOcc T j).1 ++ (signedOcc T j).2.1, hSourceTarget.symm⟩
    obtain ⟨z, hz⟩ := List.suffix_of_suffix_length_le hTargetRight hOwnRight (by omega)
    have hRightCut : (familyOcc T i).2.2 = z ++ (signedOcc T j).2.2 := hz.symm
    have hBodyCut : (signedOcc T j).2.1 = head ++ z := by
      apply List.append_cancel_right (bs := (signedOcc T j).2.2)
      apply List.append_cancel_left (as := (signedOcc T j).1)
      simpa only [← hHead, hRightCut, List.append_assoc] using hSourceTarget.symm.trans hSourceOwn
    have hHeadLength := congrArg List.length hHead
    have hBodyLength := congrArg List.length hBodyCut
    simp only [List.length_append] at hHeadLength hBodyLength
    have hzLong : (signedRoots T j).toWord.length ≤ z.length := by omega
    have hzSub : z <:+: (signedOcc T j).2.1 :=
      ⟨head, [], by simpa only [List.append_nil] using hBodyCut.symm⟩
    obtain ⟨aligned, alignedK, hAligned, hAlignedLength, hAlignedPeriod⟩ :=
      exists_aligned_rank_period m n hm hn hbound 2 (by omega) hcores
        (signedRoots T j) (hSigned.side T j).relator z targetK (hzSub.trans hTargetPeriod.isInfix)
    obtain ⟨letter, hConstant⟩ := selected_rank_two_face_open_gap_after_overlap hm hn hbound hcores
      (words (insert i T)) aligned e₁ e₂ e₃ (P.toWord ++ d₃.toWord) middle Q.toWord z
      (signedOcc T j).2.2 (signedOcc (insert i T) i).1 (signedOcc (insert i T) i).2.1
      (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1 G c d S U h₂ hOutput
      (hR.symm.trans hRightCut) hAligned alignedK hAlignedPeriod
      (by simpa only [hAlignedLength] using hzLong) hTargetNew hNewGap hEndpoint
    exact ⟨G, [], [], by simp only [List.append_nil], ⟨letter, hConstant⟩,
      List.nil_infix, ⟨letter, rfl⟩⟩

private theorem actual_rank_two_signed_face_cropped_middle_gap_left
    {m n N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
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
    (hCert : RankCertificationFamilyHypotheses m n 2 N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n 2 N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (i j : Fin N) (hj : j ∉ T) (hij : i < j)
    (hTargetLong : 47 * (signedRoots T i).toWord.length ≤ (signedOcc T i).2.1.length)
    (preparedMiddle : List (Fin m × Bool))
    (hOldGaps : ∀ M : List (Fin m × Bool),
      (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M →
      ∃ P Z S : List (Fin m × Bool), M = P ++ Z ++ S ∧
        (∃ letter : Fin m × Bool, P = List.replicate P.length letter) ∧
        Z <:+: preparedMiddle ∧ (∃ letter : Fin m × Bool, S = List.replicate S.length letter))
    (G : List (Fin m × Bool))
    (hNewGap : (signedOcc (insert j T) j).1 =
      (signedOcc (insert j T) i).1 ++ (signedOcc (insert j T) i).2.1 ++ G) :
    ∃ P Z S : List (Fin m × Bool), G = P ++ Z ++ S ∧
      (∃ letter : Fin m × Bool, P = List.replicate P.length letter) ∧
      Z <:+: preparedMiddle ∧ (∃ letter : Fin m × Bool, S = List.replicate S.length letter) := by
  classical
  have hcores : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  have hCertInv := rank_certification_family_inv hm hn hbound (by omega : 0 < 2) hcores hCert
  have hSignedInv := rank_certification_signed_family_inv hm hn hbound (by omega : 0 < 2) hcores
      hCert hSigned
  have hMirror (U : Finset (Fin N)) : (U.image Fin.rev).image Fin.rev = U := by
    rw [Finset.image_image]
    simp only [Function.comp_def, Fin.rev_rev, Finset.image_id']
  have hjInv : j.rev ∉ T.image Fin.rev := by
    intro hmem
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hmem
    exact hj (Fin.rev_injective hkj ▸ hk)
  have hijInv : j.rev < i.rev := by
    change N - (j.val + 1) < N - (i.val + 1)
    have hiBound := i.isLt
    have hjBound := j.isLt
    change i.val < j.val at hij
    omega
  have hInvPeriod := (hSignedInv.side (T.image Fin.rev) i.rev).period_length
  dsimp only at hInvPeriod
  simp only [hMirror, Fin.rev_rev] at hInvPeriod
  have hInvLength : ((FreeGroup.mk (signedOcc T i).2.1)⁻¹ * (signedRoots T i)⁻¹ *
      FreeGroup.mk (signedOcc T i).2.1).toWord.length = (signedRoots T i).toWord.length :=
    hInvPeriod.trans (hSigned.side T i).period_length.symm
  have hTailGap (U : Finset (Fin N)) (M : List (Fin m × Bool))
      (hGap : (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ M) :
      (signedOcc U i).2.2 = M ++ (signedOcc U j).2.1 ++ (signedOcc U j).2.2 := by
    have hWordI := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (hSigned.side U i).maximal).2.1
    have hWordJ := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (hSigned.side U j).maximal).2.1
    apply List.append_cancel_left (as := (signedOcc U i).1 ++ (signedOcc U i).2.1)
    simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
  have hNewGapInv : FreeGroup.invRev (signedOcc (insert j T) i).2.2 =
      FreeGroup.invRev (signedOcc (insert j T) j).2.2 ++
        FreeGroup.invRev (signedOcc (insert j T) j).2.1 ++ FreeGroup.invRev G := by
    simpa only [FreeGroup.invRev_append, List.append_assoc] using
      congrArg FreeGroup.invRev (hTailGap (insert j T) G hNewGap)
  have hInv := actual_rank_two_signed_face_cropped_middle_gap hm hn hbound hprev hCertInv hSignedInv
    (T.image Fin.rev) j.rev i.rev hjInv hijInv
    (by simpa only [hMirror, Fin.rev_rev, FreeGroup.invRev_length, hInvLength] using hTargetLong)
    (FreeGroup.invRev preparedMiddle)
    (by
      intro M hGapInv
      dsimp only at hGapInv
      simp only [hMirror, Fin.rev_rev] at hGapInv
      have hContext := congrArg FreeGroup.invRev hGapInv
      simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc] at hContext
      have hWordI := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (hSigned.side T i).maximal).2.1
      have hWordJ := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (hSigned.side T j).maximal).2.1
      have hOldGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++
          FreeGroup.invRev M := by
        apply List.append_cancel_right (bs := (signedOcc T j).2.1 ++ (signedOcc T j).2.2)
        simpa only [hContext, List.append_assoc] using hWordJ.symm.trans hWordI
      obtain ⟨P, Z, S, hM, ⟨c, hP⟩, hZ, ⟨d, hS⟩⟩ :=
        hOldGaps (FreeGroup.invRev M) hOldGap
      have hMInv := congrArg FreeGroup.invRev hM
      simp only [FreeGroup.invRev_invRev, FreeGroup.invRev_append, List.append_assoc] at hMInv
      refine ⟨FreeGroup.invRev S, FreeGroup.invRev Z, FreeGroup.invRev P,
        by simpa only [List.append_assoc] using hMInv,
        ⟨(d.1, !d.2), ?_⟩, invRev_isInfix hZ, ⟨(c.1, !c.2), ?_⟩⟩
      · rw [FreeGroup.invRev_length]
        simpa only [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]
          using congrArg FreeGroup.invRev hS
      · rw [FreeGroup.invRev_length]
        simpa only [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]
          using congrArg FreeGroup.invRev hP)
    (FreeGroup.invRev G)
    (by simpa only [Finset.image_insert, hMirror, Fin.rev_rev] using hNewGapInv)
  obtain ⟨P, Z, S, hG, ⟨c, hP⟩, hZ, ⟨d, hS⟩⟩ := hInv
  have hGInv := congrArg FreeGroup.invRev hG
  simp only [FreeGroup.invRev_invRev, FreeGroup.invRev_append, List.append_assoc] at hGInv
  refine ⟨FreeGroup.invRev S, FreeGroup.invRev Z, FreeGroup.invRev P,
    by simpa only [List.append_assoc] using hGInv,
    ⟨(d.1, !d.2), ?_⟩, ?_, ⟨(c.1, !c.2), ?_⟩⟩
  · rw [FreeGroup.invRev_length]
    simpa only [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]
      using congrArg FreeGroup.invRev hS
  · simpa only [FreeGroup.invRev_invRev] using invRev_isInfix hZ
  · rw [FreeGroup.invRev_length]
    simpa only [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]
      using congrArg FreeGroup.invRev hP

private theorem signed_gap_eq_iff_at_pair_mask
    {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hGraph : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (T : Finset (Fin N)) (i j : Fin N) (hij : i ⋖ j) (G : List (Fin m × Bool)) :
    ((signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G ↔
      (signedOcc (T.filter (fun k => k = i ∨ k = j)) j).1 =
        (signedOcc (T.filter (fun k => k = i ∨ k = j)) i).1 ++
          (signedOcc (T.filter (fun k => k = i ∨ k = j)) i).2.1 ++ G)  := by
  exact rank_signed_body_gap_iff_at_pair_mask hSigned hGraph T i j hij G

private theorem exists_selected_rank_one_cap_for_constant_original_rank_two_gap
    {m n N : ℕ} {A : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool} {corners : Fin N → Bool → Finset (Fin N)}
    (hData : RankWinnerComparisonDataHypotheses m n 2 N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hbound : 491 ≤ n) (hsmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) A)
    (hm : 2 ≤ m) (hn : Odd n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (i j : Fin N) (hCover : i ⋖ j)
    (hBaseGaps : ∀ M : List (Fin m × Bool),
      (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ M →
        ∃ letter : Fin m × Bool, M = List.replicate M.length letter)
    (T : Finset (Fin N)) (G : List (Fin m × Bool))
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G) :
    ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
      H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
      triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧ G <:+: d₃.toWord := by
  classical
  have hne : i ≠ j := ne_of_lt hCover.lt
  have hBaseLong (k : Fin N) :
      47 * (signedRoots ∅ k).toWord.length ≤ (signedOcc ∅ k).2.1.length := by
    have hOrig := (hData.signed.side ∅ k).unprocessed (Finset.notMem_empty k)
    have hk : k ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
    have hPeriod := (hData.family.stage ∅).period_length k hk
    have hLong := (hData.family.original_bounds k).1
    have hLower := (Nat.mul_le_mul_right (lengths k) (by omega : 47 ≤ 78)).trans hLong
    simpa only [hOrig.1, hOrig.2, hPeriod] using hLower
  have hProcessedLong (U : Finset (Fin N)) (k : Fin N) (hk : k ∈ U) :
      47 * (signedRoots U k).toWord.length ≤ (signedOcc U k).2.1.length := by
    exact (prepared_rank_two_mark_lengths hData hbound hsmall U k hk).1
  have hSingleI (M : List (Fin m × Bool))
      (hM : (signedOcc {i} j).1 = (signedOcc {i} i).1 ++ (signedOcc {i} i).2.1 ++ M) :
      ∃ letter : Fin m × Bool, M = List.replicate M.length letter := by
    apply actual_rank_two_signed_face_constant_gap hm hn hbound hprev hData.family hData.signed
      ∅ i j (Finset.notMem_empty i) hCover (hBaseLong j) hBaseGaps M
    simpa only [Finset.insert_empty] using hM
  have hSingleJ (M : List (Fin m × Bool))
      (hM : (signedOcc {j} j).1 = (signedOcc {j} i).1 ++ (signedOcc {j} i).2.1 ++ M) :
      ∃ letter : Fin m × Bool, M = List.replicate M.length letter := by
    apply actual_rank_two_signed_face_constant_gap_left hm hn hbound hprev hData.family hData.signed
      ∅ i j (Finset.notMem_empty j) hCover (hBaseLong i) hBaseGaps M
    simpa only [Finset.insert_empty] using hM
  have hBoth (M : List (Fin m × Bool))
      (hM : (signedOcc {i, j} j).1 = (signedOcc {i, j} i).1 ++ (signedOcc {i, j} i).2.1 ++ M) :
      ∃ letter : Fin m × Bool, M = List.replicate M.length letter := by
    apply actual_rank_two_signed_face_constant_gap_left hm hn hbound hprev hData.family hData.signed
      {i} i j (by simp only [Finset.mem_singleton, hne.symm, not_false_eq_true]) hCover
      (hProcessedLong {i} i (Finset.mem_singleton_self i)) hSingleI M
    simpa only [Finset.pair_comm] using hM
  have hCases (T : Finset (Fin N)) (hT : T ⊆ {i, j}) : T = ∅ ∨ T = {i} ∨ T = {j} ∨ T = {i, j} := by
    by_cases hiT : i ∈ T
    · by_cases hjT : j ∈ T
      · exact Or.inr (Or.inr (Or.inr (Finset.Subset.antisymm hT (by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hiT
          · exact hjT))))
      · right
        left
        apply Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hiT)
        intro k hk
        have hkPair := hT hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkPair
        rcases hkPair with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact False.elim (hjT hk)
    · by_cases hjT : j ∈ T
      · right
        right
        left
        apply Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hjT)
        intro k hk
        have hkPair := hT hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkPair
        rcases hkPair with rfl | rfl
        · exact False.elim (hiT hk)
        · exact Finset.mem_singleton_self _
      · left
        apply Finset.Subset.antisymm ?_ (Finset.empty_subset _)
        intro k hk
        have hkPair := hT hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkPair
        rcases hkPair with rfl | rfl
        · exact False.elim (hiT hk)
        · exact False.elim (hjT hk)
  have hPairGap := (signed_gap_eq_iff_at_pair_mask hData.signed hData.family.graph T i j hCover
      G).mp hGap
  let U := T.filter (fun k => k = i ∨ k = j)
  have hU : U ⊆ {i, j} := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with rfl | rfl <;> simp
  have hMono : ∃ letter : Fin m × Bool, G = List.replicate G.length letter := by
    change (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ G at hPairGap
    rcases hCases U hU with hEmpty | hI | hJ | hIJ
    · exact hBaseGaps G (by simpa only [hEmpty] using hPairGap)
    · exact hSingleI G (by simpa only [hI] using hPairGap)
    · exact hSingleJ G (by simpa only [hJ] using hPairGap)
    · exact hBoth G (by simpa only [hIJ] using hPairGap)
  obtain ⟨letter, hG⟩ := hMono
  have hWord := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (hData.signed.side T j).maximal).2.1
  have hGsub : G <:+: (words T).toWord :=
    ⟨(signedOcc T i).1 ++ (signedOcc T i).2.1, (signedOcc T j).2.1 ++ (signedOcc T j).2.2,
      by simpa only [hGap, List.append_assoc] using hWord.symm⟩
  have hBalanced : G.length ≤ n / 2 := (canonicalWords_one_iff n hn (words T)).mp
    (hData.signed.side T i).canonical letter.1 letter.2 G.length
      (by change List.replicate G.length letter <:+: (words T).toWord
          rw [← hG]
          exact hGsub)
  exact exists_selected_rank_one_outgoing_containing_constant_word hn
      (hprev 1 le_rfl).toRankCoreHypotheses
    G letter G.length hG hBalanced

private theorem exists_selected_rank_one_cap_for_essential_rank_two_gap
    {m n N : ℕ} {A : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool} {corners : Fin N → Bool → Finset (Fin N)}
    (hData : RankWinnerComparisonDataHypotheses m n 2 N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hbound : 491 ≤ n) (hsmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) A)
    (hm : 2 ≤ m) (hn : Odd n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (i j : Fin N) (hCover : i ⋖ j) (hEssential : interacts i j)
    (T : Finset (Fin N)) (G : List (Fin m × Bool))
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G) :
    ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
      H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
      triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧ G <:+: d₃.toWord := by
  apply exists_selected_rank_one_cap_for_constant_original_rank_two_gap
    hData hbound hsmall hm hn hprev i j hCover ?_ T G hGap
  intro M hM
  obtain ⟨letter, hMono, _hBalanced⟩ := rank_two_essential_gap_is_balanced_constant
    hm hn hbound hprev hData.family hData.signed hData.policy i j hCover.lt hEssential M hM
  exact ⟨letter, hMono⟩

private theorem exists_rank_two_wide_affected_region_of_nonempty_run
    {m n N : ℕ} {A : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool} {corners : Fin N → Bool → Finset (Fin N)}
    {choice : ℕ → Bool}
    (hRun : RankWinnerRunHypotheses m n 2 N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
    (hNonempty : (Finset.univ.filter (fun i : Fin N => choice i.val = true)).Nonempty) :
    ∃ P : FreeGroup (Fin m),
      P.toWord <+: A.toWord ∧
      P.toWord <+: (words (Finset.univ.filter (fun i : Fin N => choice i.val = true))).toWord ∧
      RankWinnerAffectedRegionHypotheses (triangles := triangles) m n 2 A
        (words (Finset.univ.filter (fun i : Fin N => choice i.val = true))) A 1 P 1 := by
  classical
  let mask := Finset.univ.filter (fun i : Fin N => choice i.val = true)
  let i := mask.min' hNonempty
  let j := mask.max' hNonempty
  have hi : i ∈ mask := Finset.min'_mem mask hNonempty
  have hj : j ∈ mask := Finset.max'_mem mask hNonempty
  have hExtremal : ∀ k ∈ mask, i ≤ k ∧ k ≤ j := fun k hk =>
    ⟨Finset.min'_le mask k hk, Finset.le_max' mask k hk⟩
  obtain ⟨P, Qᵢ, hDi, hP, _, _, _, _⟩ :=
    exists_rank_selected_singleton_boundaries_with_marked_caps hm hn hbound (by omega : 2 ≤ 2)
      hprev hRun.family hRun.signed i
  obtain ⟨Pⱼ, Q, hDj, _, hQ, _, _, _⟩ :=
    exists_rank_selected_singleton_boundaries_with_marked_caps hm hn hbound (by omega : 2 ≤ 2)
      hprev hRun.family hRun.signed j
  have hPrefixSource : P.toWord <+: A.toWord := by
    obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, _, _, _, hLeftCut, _⟩ := hDi.diagram
    have hSource := ((isMaximalRankOccurrence_iff n 2 (words ∅)
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2).mp
        ((hRun.family.stage ∅).maximal i (by simp))).2.1
    rw [hRun.family.source] at hSource
    exact ⟨d₁.toWord ++ (familyOcc ∅ i).2.1 ++ (familyOcc ∅ i).2.2, by
      simpa only [hLeftCut, List.append_assoc] using hSource.symm⟩
  have hPrefixPersistent (T : Finset (Fin N)) (hT : T ⊆ mask) (hiT : i ∈ T) :
      P.toWord <+: (words T).toWord :=
    hRun.signed.prefix_of_first_processed_cut i T hiT
      (fun k hk => (hExtremal k (hT hk)).1) P.toWord hP
  have hSuffixPersistent (T : Finset (Fin N)) (hT : T ⊆ mask) (hjT : j ∈ T) :
      Q.toWord <:+ (words T).toWord :=
    hRun.signed.suffix_of_last_processed_cut j T hjT
      (fun k hk => (hExtremal k (hT hk)).2) Q.toWord hQ
  have hAffected : RankWinnerAffectedRegionHypotheses (triangles := triangles) m n 2 A
      (words mask) A 1 P 1 := by
    refine ⟨?_⟩
    exact ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
      familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
      signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
      allowedLeft, allowedRight, minimum, corners, choice, hRun, rfl,
      Or.inr ⟨i, j, P, Qᵢ, Pⱼ, Q, hi, hj, hExtremal, hDi, hDj,
        hPrefixPersistent, hSuffixPersistent, hPrefixSource, List.prefix_refl _, Or.inr rfl,
        List.suffix_refl _,
        by rw [FreeGroup.toWord_one]; exact List.nil_suffix,
        Or.inl rfl⟩⟩
  exact ⟨P, hPrefixSource, hPrefixPersistent mask (fun _ hk => hk) hi, hAffected⟩

section RankTwoPrefixDecisionEscape

variable {m n N M : ℕ} {A B : FreeGroup (Fin m)}
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N))
    (otherLengths : Fin M → ℕ)
    (otherCores : Fin M → List (Fin m × Bool)) (otherCoreRoots : Fin M → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideCores : Fin M → Bool → List (Fin m × Bool))
    (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (otherInteracts : Fin M → Fin M → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (otherMinimum : Fin M → Bool → Bool × Bool)
    (otherCorners : Fin M → Bool → Finset (Fin M))
    (choice otherChoice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n 2 N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n 2 M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)

include hRun in
private theorem rank_two_right_context_at_left_mask_from_base
    (base S : Finset (Fin N)) (j : Fin N) (hLeft : ∀ i ∈ S, i < j) :
    (signedOcc (base ∪ S) j).2.2 = (signedOcc base j).2.2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.union_empty]
  | @insert i S hi ih =>
    have hij := hLeft i (Finset.mem_insert_self i S)
    have hRest := ih (fun k hk => hLeft k (Finset.mem_insert_of_mem hk))
    rw [Finset.union_insert]
    by_cases hiBase : i ∈ base ∪ S
    · simpa only [Finset.insert_eq_of_mem hiBase] using hRest
    · exact ((hRun.signed.face (base ∪ S) i hiBase j (ne_of_gt hij)).after_context hij).1.trans
        hRest

include hRun in
private theorem rank_two_body_lower_at_left_mask_from_base
    (base S : Finset (Fin N)) (j : Fin N) (hLeft : ∀ i ∈ S, i < j) :
    (signedOcc base j).2.1.length <
      (signedOcc (base ∪ S) j).2.1.length + 31 * lengths j := by
  classical
  let body := fun U : Finset (Fin N) => (signedOcc (base ∪ U) j).2.1
  have hd : 0 < lengths j := hRun.tables.period_pos j
  have hLocal (U : Finset (Fin N)) (_hU : U ⊆ S) (i : Fin N)
      (hi : i ∈ S \ U) (hNot : ¬i ⋖ j) : body (insert i U) = body U := by
    have hij := hLeft i (Finset.mem_sdiff.mp hi).1
    have hNotE : ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
      intro hEdge
      rcases (hRun.family.graph i j).mp hEdge with hCover | hCover
      · exact hNot hCover
      · exact lt_asymm hij hCover.lt
    dsimp only [body]
    rw [Finset.union_insert]
    by_cases hiBase : i ∈ base ∪ U
    · rw [Finset.insert_eq_of_mem hiBase]
    · exact ((hRun.signed.face (base ∪ U) i hiBase j (ne_of_gt hij)).noninteracting hNotE).1
  have hStep (i : Fin N) (hi : i ∈ S) (_hCover : i ⋖ j) :
      (body ∅).length < (body {i}).length + 31 * lengths j ∧
        (body {i}).length < (body ∅).length + 31 * lengths j := by
    dsimp only [body]
    rw [Finset.union_empty, Finset.union_singleton]
    by_cases hiBase : i ∈ base
    · rw [Finset.insert_eq_of_mem hiBase]
      constructor <;> omega
    · have hFace := hRun.signed.face base i hiBase j (ne_of_gt (hLeft i hi))
      exact ⟨hFace.length_lower_change, hFace.length_upper_change⟩
  have hBound := finite_single_neighbour_word_diameter (fun i : Fin N => i ⋖ j) S body
    (lengths j) hd (fun i _ k _ hi hk => hi.unique_left hk) hLocal hStep
    ∅ S (Finset.empty_subset _) (Finset.Subset.refl _)
  simpa only [body, Finset.union_empty] using hBound.1

include hRun in
private theorem rank_two_earlier_ends_before_moving_guard
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (base selected : Finset (Fin N)) (hDisjoint : Disjoint selected base)
    (j : Fin N) (hBefore : ∀ i ∈ selected, i < j)
    (a c : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n 2)
    (hPeriod : c.toWord.length = lengths j)
    (basePrefix tail ownerLeft ownerRight : List (Fin m × Bool))
    (hBase : (words base).toWord = basePrefix ++ (List.replicate 15 c.toWord).flatten ++ tail)
    (hOwner : (signedOcc base j).2.1 =
      ownerLeft ++ (List.replicate 15 c.toWord).flatten ++ ownerRight)
    (hTail : tail = ownerRight ++ (signedOcc base j).2.2)
    (hReserve : 32 * lengths j ≤ ownerLeft.length)
    (hMarkers : ∀ i ∈ selected, ∃ P between : List (Fin m × Bool),
      (familyOcc base i).2.2 = P ++ (List.replicate 15 a.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail) :
    ∀ S : Finset (Fin N), S ⊆ selected → ∃ outputHead : List (Fin m × Bool),
      (words (base ∪ S)).toWord = outputHead ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
      ∀ i ∈ selected, (signedOcc (base ∪ S) i).1.length +
        (signedOcc (base ∪ S) i).2.1.length <
          (outputHead ++ (List.replicate 15 c.toWord).flatten).length := by
  classical
  intro S hS
  obtain ⟨outputHead, hWord⟩ := rank_certification_suffix_guard_at_every_mask_of_markers_from_base
    hm hn hbound (by omega : 0 < 2) hprev hRun.family hRun.signed
    base selected hDisjoint a c ha basePrefix tail hBase hMarkers S hS
  have hLeft : ∀ i ∈ S, i < j := fun i hi => hBefore i (hS hi)
  have hRight := rank_two_right_context_at_left_mask_from_base
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners choice hRun base S j hLeft
  have hBody := rank_two_body_lower_at_left_mask_from_base
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners choice hRun base S j hLeft
  have hOwnerLen := congrArg List.length hOwner
  have hOutput := ((isMaximalRankOccurrence_iff n 2 (words (base ∪ S)) _ _ _).mp
    (hRun.signed.side (base ∪ S) j).maximal).2.1
  have hOutputLen := congrArg List.length (hOutput.symm.trans hWord)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate,
    hPeriod, hTail, hRight] at hOwnerLen hOutputLen
  refine ⟨outputHead, hWord, ?_⟩
  intro i hi
  obtain ⟨I, hI⟩ := (hRun.signed.side (base ∪ S) i).fractional
  obtain ⟨J, hJ⟩ := (hRun.signed.side (base ∪ S) j).fractional
  have hEnd := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hRun.signed.side (base ∪ S)
      i).maximal).end_le_start_add_sixteen
    m n hm hn hbound 2 (by omega) hprev (words (base ∪ S))
    (signedOcc (base ∪ S) i).1 (signedOcc (base ∪ S) i).2.1 (signedOcc (base ∪ S) i).2.2
    (signedOcc (base ∪ S) j).1 (signedOcc (base ∪ S) j).2.1 (signedOcc (base ∪ S) j).2.2
    (hRun.signed.side (base ∪ S) j).maximal
    (signedRoots (base ∪ S) i) (signedRoots (base ∪ S) j)
    (hRun.signed.side (base ∪ S) i).relator (hRun.signed.side (base ∪ S) j).relator
    I J hI hJ (hRun.signed.ordered (base ∪ S) (hBefore i hi))
  rw [(hRun.signed.side (base ∪ S) j).period_length] at hEnd
  have hEnd' := hEnd.2
  simp only [List.length_append, PowerRemainder.length_flatten_replicate, hPeriod]
  omega

include hRun in
private theorem exists_rank_two_initial_unturned_guard
    (j : Fin N) :
    ∃ P tail ownerLeft ownerRight firstPrefix between : List (Fin m × Bool),
      (words ∅).toWord = P ++ (List.replicate 15 (signedRoots ∅ j).toWord).flatten ++ tail ∧
      (signedOcc ∅ j).2.1 = ownerLeft ++
        (List.replicate 15 (signedRoots ∅ j).toWord).flatten ++ ownerRight ∧
      tail = ownerRight ++ (signedOcc ∅ j).2.2 ∧
      32 * lengths j ≤ ownerLeft.length ∧
      (words ∅).toWord = firstPrefix ++
        (List.replicate 15 (signedRoots ∅ j).toWord).flatten ++ between ++
        (List.replicate 15 (signedRoots ∅ j).toWord).flatten ++ tail ∧
      (signedOcc ∅ j).1.length + 16 * lengths j ≤ firstPrefix.length ∧
      P = (signedOcc ∅ j).1 ++ (List.replicate 32 (signedRoots ∅ j).toWord).flatten := by
  obtain ⟨K, hPeriod⟩ := (hRun.signed.side ∅ j).fractional
  have hOriginal := ((hRun.signed.side ∅ j).unprocessed (by simp)).1
  have hLong : 78 * (signedRoots ∅ j).toWord.length ≤ (signedOcc ∅ j).2.1.length := by
    simpa only [(hRun.signed.side ∅ j).period_length, hOriginal] using
      (hRun.family.original_bounds j).1
  obtain ⟨right, hBody, _hRightLong⟩ := exists_original_periodic_guard_at_offset
    (signedRoots ∅ j).toWord (signedOcc ∅ j).2.1 K 32 15 31 hPeriod (by simpa using hLong)
  have hSplit : (List.replicate 32 (signedRoots ∅ j).toWord).flatten =
      (List.replicate 16 (signedRoots ∅ j).toWord).flatten ++
        (List.replicate 15 (signedRoots ∅ j).toWord).flatten ++ (signedRoots ∅ j).toWord := by
    conv_lhs => rw [show 32 = (16 + 15) + 1 by omega]
    rw [List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append,
      List.replicate_one, List.flatten_singleton]
  have hWord := ((isMaximalRankOccurrence_iff n 2 (words ∅) _ _ _).mp
    (hRun.signed.side ∅ j).maximal).2.1
  refine ⟨(signedOcc ∅ j).1 ++ (List.replicate 32 (signedRoots ∅ j).toWord).flatten,
    right ++ (signedOcc ∅ j).2.2,
    (List.replicate 32 (signedRoots ∅ j).toWord).flatten, right,
    (signedOcc ∅ j).1 ++ (List.replicate 16 (signedRoots ∅ j).toWord).flatten,
    (signedRoots ∅ j).toWord, ?_, hBody, rfl, ?_, ?_, ?_, rfl⟩
  · simpa only [hBody, List.append_assoc] using hWord
  · simp only [PowerRemainder.length_flatten_replicate,
      (hRun.signed.side ∅ j).period_length, le_refl]
  · simpa only [hBody, hSplit, List.append_assoc] using hWord
  · simp only [List.length_append, PowerRemainder.length_flatten_replicate,
      (hRun.signed.side ∅ j).period_length, le_refl]

include hRun in
private theorem exists_rank_two_initial_processed_guard
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (j : Fin N) :
    ∃ P tail ownerLeft ownerRight firstPrefix between : List (Fin m × Bool),
      (words {j}).toWord = P ++ (List.replicate 15 (signedRoots ∅ j)⁻¹.toWord).flatten ++ tail ∧
      (signedOcc {j} j).2.1 = ownerLeft ++
        (List.replicate 15 (signedRoots ∅ j)⁻¹.toWord).flatten ++ ownerRight ∧
      tail = ownerRight ++ (signedOcc {j} j).2.2 ∧
      32 * lengths j ≤ ownerLeft.length ∧
      (words {j}).toWord = firstPrefix ++
        (List.replicate 15 (signedRoots ∅ j)⁻¹.toWord).flatten ++ between ++
        (List.replicate 15 (signedRoots ∅ j)⁻¹.toWord).flatten ++ tail ∧
      (signedOcc {j} j).1.length + 16 * lengths j ≤ firstPrefix.length ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) (FreeGroup.mk P) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i))
          (FreeGroup.mk (signedOcc ∅ j).1 * (signedRoots ∅ j)⁻¹ ^ 47) := by
  classical
  let a := signedRoots ∅ j
  let c := a⁻¹
  let V := (a ^ n)⁻¹ * FreeGroup.mk (signedOcc ∅ j).2.1
  have ha : a ^ n ∈ relators n 2 := (hRun.signed.side ∅ j).relator
  have hc : c ^ n ∈ relators n 2 := by
    simpa only [c, inv_pow] using relators_inv_of_core n 2 (by omega) (by omega) hprev (a ^ n) ha
  have haLen : a.toWord.length = lengths j := (hRun.signed.side ∅ j).period_length
  have hcLen : c.toWord.length = lengths j := by
    simpa only [c, FreeGroup.toWord_inv, FreeGroup.invRev_length] using haLen
  have hOriginal := (hRun.signed.side ∅ j).unprocessed (by simp)
  obtain ⟨K, hPeriod⟩ := (hRun.signed.side ∅ j).fractional
  have hUpper : (signedOcc ∅ j).2.1.length ≤ (n - 123) * a.toWord.length := by
    simpa only [haLen, hOriginal.1] using hRun.original_upper j
  have hLength : (signedOcc ∅ j).2.1.length ≤ n * a.toWord.length :=
    hUpper.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 123))
  obtain ⟨hV, hVsum⟩ := complement_prefix_and_length a
    (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) a ha).2 n
    (signedOcc ∅ j).2.1 K hPeriod hLength V rfl
  have hV' : V.toWord <+: (List.replicate n c.toWord).flatten := by
    simpa only [c, FreeGroup.toWord_inv] using hV
  have hn123 : n * a.toWord.length =
      (n - 123) * a.toWord.length + 123 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 123 ≤ n)]
  have hVlong : 123 * c.toWord.length ≤ V.toWord.length := by
    simp only [c, FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega
  obtain ⟨p, d₁, d₂, d₃, e, middle, rawTail, hOld⟩ :=
    hRun.signed.processed_diagram {j} j (by simp)
  have hDiagram : RankComplementDiagramHypotheses m n 2 (signedOcc ∅ j).1 V.toWord
      (words {j}) p d₁ d₂ d₃ e (signedRoots {j} j) middle rawTail (signedOcc {j} j)
        c.toWord.length := by
    simpa only [Finset.erase_singleton, V, a, hOriginal.1, hOriginal.2, hcLen] using hOld
  obtain ⟨x, y, Q, ownerLeft, ownerRight, hRaw, _hMiddle, hx, _hy, hWord,
      hOwner, hLeft, hTail, hReserve, _hReserveRight, hClass, _hEndClass⟩ :=
    rank_complement_diagram_offset_guard m n hm hn hbound 2 (by omega) hprev c hc
      (signedOcc ∅ j).1 V.toWord n 47 15 32 46 hV' (by simpa using hVlong) (by omega)
      (words {j}) p d₁ d₂ d₃ e (signedRoots {j} j) middle rawTail (signedOcc {j} j) hDiagram
  have hD : d₂.toWord <+: V.toWord :=
    ⟨middle ++ e.toWord, by simpa only [List.append_assoc] using hDiagram.raw.symm⟩
  have hDshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound 2 (by omega) hprev c d₂ hc 15 n (IsCanonicalTriangle.free
        hDiagram.triangle).2.1
      d₂.toWord (List.infix_refl _) (hD.isInfix.trans hV'.isInfix)
  have h31 : (List.replicate 31 c.toWord).flatten <+: V.toWord :=
    (flatten_replicate_prefix c.toWord (by omega : 31 ≤ 47)).trans
      ⟨(List.replicate 15 c.toWord).flatten ++ Q, by simpa only [List.append_assoc] using hRaw.symm⟩
  obtain ⟨xBefore, hxBefore⟩ := List.prefix_of_prefix_length_le hD h31 (by
    rw [PowerRemainder.length_flatten_replicate]
    omega)
  have h47 : (List.replicate 47 c.toWord).flatten = (List.replicate 31 c.toWord).flatten ++
      (List.replicate 15 c.toWord).flatten ++ c.toWord := by
    conv_lhs => rw [show 47 = (31 + 15) + 1 by omega]
    rw [List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append,
      List.replicate_one, List.flatten_singleton]
  have hxSplit : x = xBefore ++ (List.replicate 15 c.toWord).flatten ++ c.toWord := by
    apply List.append_cancel_left (as := d₂.toWord)
    simpa only [← hxBefore, List.append_assoc] using hx.symm.trans h47
  have hxBeforeLen := congrArg List.length hxBefore
  have hStart := hDiagram.contains_start
  simp only [List.length_append, PowerRemainder.length_flatten_replicate, hcLen] at hxBeforeLen
  refine ⟨p.toWord ++ d₃.toWord ++ x, y ++ rawTail, ownerLeft, ownerRight,
    p.toWord ++ d₃.toWord ++ xBefore, c.toWord, hWord, hOwner, hTail,
    (by simpa only [hcLen] using hReserve.le), ?_, ?_, hClass⟩
  · simpa only [hxSplit, List.append_assoc] using hWord
  · simp only [List.length_append]
    rw [hcLen] at hDshort
    omega

include hRun in
private theorem exists_rank_two_guard_profiles_inside_last_side
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (j : Fin N) (own : Bool) (selected : Finset (Fin N))
    (hBefore : ∀ i ∈ selected, i < j) :
    let c := if own then (signedRoots ∅ j)⁻¹ else signedRoots ∅ j
    let base : Finset (Fin N) := if own then {j} else ∅
    ∃ P tail : List (Fin m × Bool),
      (words base).toWord = P ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) (FreeGroup.mk P) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i))
          (FreeGroup.mk (signedOcc ∅ j).1 * c ^ (if own then 47 else 32)) ∧
      ∀ S : Finset (Fin N), S ⊆ selected → ∃ Q : List (Fin m × Bool),
        (words (base ∪ S)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
        ∀ i ∈ selected, (signedOcc (base ∪ S) i).1.length + (signedOcc (base ∪ S) i).2.1.length <
          (Q ++ (List.replicate 15 c.toWord).flatten).length := by
  classical
  let c := if own then (signedRoots ∅ j)⁻¹ else signedRoots ∅ j
  let base : Finset (Fin N) := if own then {j} else ∅
  have hPeriod : c.toWord.length = lengths j := by
    cases own <;> simpa only [c, Bool.false_eq_true, ite_false, ite_true,
      FreeGroup.toWord_inv, FreeGroup.invRev_length] using (hRun.signed.side ∅ j).period_length
  have hc : c ^ n ∈ relators n 2 := by
    cases own
    · exact (hRun.signed.side ∅ j).relator
    · simpa only [c, ite_true, inv_pow] using relators_inv_of_core n 2 (by omega) (by omega)
        hprev ((signedRoots ∅ j) ^ n) (hRun.signed.side ∅ j).relator
  have hDisjoint : Disjoint selected base := by
    apply Finset.disjoint_left.mpr
    intro i hi hiBase
    cases own
    · simp only [base, Bool.false_eq_true, ite_false, Finset.notMem_empty] at hiBase
    · have hij : i = j := by simpa only [base, ite_true, Finset.mem_singleton] using hiBase
      exact (ne_of_lt (hBefore i hi)) hij
  have hData : ∃ P tail ownerLeft ownerRight firstPrefix between : List (Fin m × Bool),
      (words base).toWord = P ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
      (signedOcc base j).2.1 = ownerLeft ++ (List.replicate 15 c.toWord).flatten ++ ownerRight ∧
      tail = ownerRight ++ (signedOcc base j).2.2 ∧
      32 * lengths j ≤ ownerLeft.length ∧
      (words base).toWord = firstPrefix ++ (List.replicate 15 c.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail ∧
      (signedOcc base j).1.length + 16 * lengths j ≤ firstPrefix.length ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) (FreeGroup.mk P) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i))
          (FreeGroup.mk (signedOcc ∅ j).1 * c ^ (if own then 47 else 32)) := by
    cases own
    · obtain ⟨P, tail, ownerLeft, ownerRight, firstPrefix, between, hWord, hOwner, hTail,
        hReserve, hFirstWord, hFirstStart, hP⟩ := exists_rank_two_initial_unturned_guard
          lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc
              sideRoots
          signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
          allowedLeft allowedRight minimum corners choice hRun j
      refine ⟨P, tail, ownerLeft, ownerRight, firstPrefix, between,
        hWord, hOwner, hTail, hReserve, hFirstWord, hFirstStart, ?_⟩
      simp only [hP, c, Bool.false_eq_true, ite_false,
        ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
    · simpa only [c, base, ite_true] using exists_rank_two_initial_processed_guard
        lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
        signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
        allowedLeft allowedRight minimum corners choice hRun hm hn hbound hprev j
  obtain ⟨P, tail, ownerLeft, ownerRight, firstPrefix, between, hWord, hOwner, hTail,
      hReserve, hFirstWord, hFirstStart, hClass⟩ := hData
  have hMarkers : ∀ i ∈ selected, ∃ before between : List (Fin m × Bool),
      (familyOcc base i).2.2 = before ++ (List.replicate 15 c.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail := by
    intro i hi
    have hiBase : i ∉ base := fun hiBase => Finset.disjoint_left.mp hDisjoint hi hiBase
    have hOriginal := ((hRun.signed.side base i).unprocessed hiBase).1
    obtain ⟨I, hI⟩ := (hRun.signed.side base i).fractional
    obtain ⟨J, hJ⟩ := (hRun.signed.side base j).fractional
    have hEnd := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hRun.signed.side base
        i).maximal).end_le_start_add_sixteen
      m n hm hn hbound 2 (by omega) hprev (words base)
      (signedOcc base i).1 (signedOcc base i).2.1 (signedOcc base i).2.2
      (signedOcc base j).1 (signedOcc base j).2.1 (signedOcc base j).2.2
      (hRun.signed.side base j).maximal
      (signedRoots base i) (signedRoots base j)
      (hRun.signed.side base i).relator (hRun.signed.side base j).relator
      I J hI hJ (hRun.signed.ordered base (hBefore i hi))
    rw [(hRun.signed.side base j).period_length] at hEnd
    have hCurrentWord := ((isMaximalRankOccurrence_iff n 2 (words base) _ _ _).mp
      (hRun.signed.side base i).maximal).2.1
    have hFirstCut : firstPrefix ++ ((List.replicate 15 c.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail) =
        (signedOcc base i).1 ++ (signedOcc base i).2.1 ++ (signedOcc base i).2.2 := by
      simpa only [List.append_assoc] using hFirstWord.symm.trans hCurrentWord
    obtain ⟨before, hBeforeWord⟩ := exists_tail_cut_after_prefix_boundary firstPrefix
      ((List.replicate 15 c.toWord).flatten ++ between ++ (List.replicate 15 c.toWord).flatten ++
          tail)
      (signedOcc base i).1 (signedOcc base i).2.1 (signedOcc base i).2.2
      hFirstCut (hEnd.2.trans hFirstStart)
    exact ⟨before, between, by simpa only [hOriginal, List.append_assoc] using hBeforeWord⟩
  exact ⟨P, tail, hWord, hClass, rank_two_earlier_ends_before_moving_guard
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners choice hRun hm hn hbound hprev base selected hDisjoint
    j hBefore c c hc hPeriod P tail ownerLeft ownerRight hWord hOwner hTail hReserve hMarkers⟩

include hRun hOtherRun in
private theorem rank_two_signed_earlier_prefix_cubes_at_last_bit
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : StrictMono f) (hg : StrictMono g) (j : Fin N) (otherJ : Fin M)
    (hBefore : ∀ k, f k < j) (hOtherBefore : ∀ k, g k < otherJ)
    (hOwner : (signedOcc ∅ j).1 = (otherSignedOcc ∅ otherJ).1 ∧
      signedRoots ∅ j = otherSignedRoots ∅ otherJ)
    (hInitial : ∀ k, (signedOcc ∅ (f k)).1 = (otherSignedOcc ∅ (g k)).1 ∧
      (signedOcc ∅ (f k)).2.1 = (otherSignedOcc ∅ (g k)).2.1 ∧
      signedRoots ∅ (f k) = otherSignedRoots ∅ (g k)) :
    ∀ own : Bool, ∃ tail otherTail : List (Fin m × Bool),
      let c := if own then (signedRoots ∅ j)⁻¹ else signedRoots ∅ j
      let base : Finset (Fin N) := if own then {j} else ∅
      let otherBase : Finset (Fin M) := if own then {otherJ} else ∅
      ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
        (words (T.image f ∪ base)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
        (otherWords (T.image g ∪ otherBase)).toWord = Q ++
          (List.replicate 15 c.toWord).flatten ++ otherTail ∧
        (∀ k, (signedOcc (T.image f ∪ base) (f k)).1.length +
          (signedOcc (T.image f ∪ base) (f k)).2.1.length <
            (Q ++ (List.replicate 15 c.toWord).flatten).length) ∧
        ∀ k, (signedOcc (T.image f ∪ base) (f k)).1 =
            (otherSignedOcc (T.image g ∪ otherBase) (g k)).1 ∧
          (signedOcc (T.image f ∪ base) (f k)).2.1 =
            (otherSignedOcc (T.image g ∪ otherBase) (g k)).2.1 ∧
          signedRoots (T.image f ∪ base) (f k) = otherSignedRoots (T.image g ∪ otherBase)
              (g k) := by
  classical
  intro own
  let base : Finset (Fin N) := if own then {j} else ∅
  let otherBase : Finset (Fin M) := if own then {otherJ} else ∅
  let c := if own then (signedRoots ∅ j)⁻¹ else signedRoots ∅ j
  let selected := Finset.univ.image f
  let otherSelected := Finset.univ.image g
  have hSelectedBefore : ∀ i ∈ selected, i < j := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hBefore k
  have hOtherSelectedBefore : ∀ i ∈ otherSelected, i < otherJ := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hOtherBefore k
  obtain ⟨P, tail, hWord, hClass, hProfiles⟩ := exists_rank_two_guard_profiles_inside_last_side
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners choice hRun hm hn hbound hprev j own selected
        hSelectedBefore
  obtain ⟨otherP, otherTail, hOtherWord, hOtherClass, hOtherProfiles⟩ :=
    exists_rank_two_guard_profiles_inside_last_side
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight otherMinimum otherCorners otherChoice hOtherRun
      hm hn hbound hprev otherJ own otherSelected hOtherSelectedBefore
  rw [← hOwner.2] at hOtherWord hOtherProfiles
  rw [← hOwner.1, ← hOwner.2] at hOtherClass
  change (words base).toWord = P ++ (List.replicate 15 c.toWord).flatten ++ tail at hWord
  change (otherWords otherBase).toWord = otherP ++ (List.replicate 15 c.toWord).flatten ++
      otherTail at hOtherWord
  change ∀ S : Finset (Fin N), S ⊆ selected → ∃ Q : List (Fin m × Bool),
    (words (base ∪ S)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
      ∀ i ∈ selected, (signedOcc (base ∪ S) i).1.length + (signedOcc (base ∪ S) i).2.1.length <
        (Q ++ (List.replicate 15 c.toWord).flatten).length at hProfiles
  change ∀ S : Finset (Fin M), S ⊆ otherSelected → ∃ Q : List (Fin m × Bool),
    (otherWords (otherBase ∪ S)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ otherTail ∧
      ∀ i ∈ otherSelected, (otherSignedOcc (otherBase ∪ S) i).1.length +
        (otherSignedOcc (otherBase ∪ S) i).2.1.length <
          (Q ++ (List.replicate 15 c.toWord).flatten).length at hOtherProfiles
  have hc : c ^ n ∈ relators n 2 := by
    cases own
    · exact (hRun.signed.side ∅ j).relator
    · simpa only [c, ite_true, inv_pow] using relators_inv_of_core n 2 (by omega) (by omega)
        hprev ((signedRoots ∅ j) ^ n) (hRun.signed.side ∅ j).relator
  have hPrim := (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) c hc).1
  have hNot := relator_not_mem_earlier_of_definition n 2 (by omega) (by omega) (c ^ n) hc
  have hP : P = otherP := literal_prefix_eq_at_one_canonical_guard_of_class_eq (hprev 1 le_rfl)
    c hPrim hNot (words base) (otherWords otherBase)
    (hRun.signed.side base j).canonical (hOtherRun.signed.side otherBase otherJ).canonical
    P tail otherP otherTail hWord hOtherWord (hClass.trans hOtherClass.symm)
  subst otherP
  have hSelected (T : Finset (Fin K)) : T.image f ⊆ selected := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hOtherSelected (T : Finset (Fin K)) : T.image g ⊆ otherSelected := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hInside (T : Finset (Fin K)) (Q : List (Fin m × Bool))
      (hQ : (words (T.image f ∪ base)).toWord = Q ++
        (List.replicate 15 c.toWord).flatten ++ tail) (k : Fin K) :
      (signedOcc (T.image f ∪ base) (f k)).1.length +
        (signedOcc (T.image f ∪ base) (f k)).2.1.length <
          (Q ++ (List.replicate 15 c.toWord).flatten).length := by
    obtain ⟨Q₀, hQ₀, hEnds⟩ := hProfiles (T.image f) (hSelected T)
    have hQ₀' : (words (T.image f ∪ base)).toWord =
        Q₀ ++ (List.replicate 15 c.toWord).flatten ++ tail := by
      simpa only [Finset.union_comm base (T.image f)] using hQ₀
    have hQeq : Q₀ = Q := by
      apply List.append_cancel_right (bs := (List.replicate 15 c.toWord).flatten)
      apply List.append_cancel_right (bs := tail)
      simpa only [List.append_assoc] using hQ₀'.symm.trans hQ
    have hEnd := hEnds (f k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    simpa only [hQeq, Finset.union_comm base (T.image f)] using hEnd
  have hInitialBase : ∀ k, (signedOcc base (f k)).1 = (otherSignedOcc otherBase (g k)).1 ∧
      (signedOcc base (f k)).2.1 = (otherSignedOcc otherBase (g k)).2.1 ∧
      signedRoots base (f k) = otherSignedRoots otherBase (g k) := by
    by_cases hOwn : own = true
    · intro k
      have hFace := hRun.signed.face ∅ j (by simp) (f k) (ne_of_lt (hBefore k))
      have hOtherFace := hOtherRun.signed.face ∅ otherJ (by simp) (g k) (ne_of_lt (hOtherBefore k))
      have hLeft : (signedOcc base (f k)).1 = (otherSignedOcc otherBase (g k)).1 := by
        simpa only [base, otherBase, hOwn, ite_true, Finset.insert_empty] using
            (hFace.before_context (hBefore k)).1.trans
          ((hInitial k).1.trans (hOtherFace.before_context (hOtherBefore k)).1.symm)
      have hEnd : (signedOcc base (f k)).1.length + (signedOcc base (f k)).2.1.length <
          (P ++ (List.replicate 15 c.toWord).flatten).length := by
        have hEmptyWord : (words ((∅ : Finset (Fin K)).image f ∪ base)).toWord =
            P ++ (List.replicate 15 c.toWord).flatten ++ tail := by
          simpa only [Finset.image_empty, Finset.empty_union] using hWord
        simpa only [Finset.image_empty, Finset.empty_union] using hInside ∅ P hEmptyWord k
      obtain ⟨nextTail, _, _, _, hTransferred⟩ := (show IsMaximalRankOccurrence _ _ _ _ _ _ from
          (hRun.signed.side base (f k)).maximal).in_common_prefix
        m n hm hn hbound 2 hprev (words base) (otherWords otherBase)
        (signedOcc base (f k)).1 (signedOcc base (f k)).2.1 (signedOcc base (f k)).2.2
        (P ++ (List.replicate 15 c.toWord).flatten) tail otherTail
        (by simpa only [List.append_assoc] using hWord)
        (by simpa only [List.append_assoc] using hOtherWord) hEnd
      obtain ⟨I, hI⟩ := (hRun.signed.side base (f k)).fractional
      obtain ⟨J, hJ⟩ := (hOtherRun.signed.side otherBase (g k)).fractional
      have hData := maximal_rank_occurrence_data_eq_of_common_context n 2 (by omega) (by omega)
        (otherWords otherBase)
        ((signedOcc base (f k)).1, (signedOcc base (f k)).2.1, nextTail ++ otherTail)
        (otherSignedOcc otherBase (g k)) (signedRoots base (f k)) (otherSignedRoots otherBase (g k))
        I J hTransferred (hOtherRun.signed.side otherBase (g k)).maximal
        (hRun.signed.side base (f k)).relator (hOtherRun.signed.side otherBase (g k)).relator
        hI hJ (by simpa only [(hRun.signed.side base (f k)).period_length] using
          (hRun.signed.side base (f k)).lower) (Or.inl hLeft)
      exact ⟨congrArg (fun o => o.1) hData.1, congrArg (fun o => o.2.1) hData.1, hData.2⟩
    · simpa only [base, otherBase, hOwn, Bool.false_eq_true, ite_false] using hInitial
  have hUpper (T : Finset (Fin N)) (i : Fin N) (hi : i ∉ T) :
      (familyOcc T i).2.1.length ≤ (n - 46) * (familyRoots T i).toWord.length := by
    have hActive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    simpa only [(hRun.family.stage T).period_length i hActive] using
      (hRun.family.stage T).upper_le_n_sub_fortysix hActive
  have hBaseDisjoint (k : Fin K) : f k ∉ base := by
    cases own
    · exact Finset.notMem_empty _
    · simpa only [base, ite_true, Finset.mem_singleton] using ne_of_lt (hBefore k)
  have hOtherBaseDisjoint (k : Fin K) : g k ∉ otherBase := by
    cases own
    · exact Finset.notMem_empty _
    · simpa only [otherBase, ite_true, Finset.mem_singleton] using ne_of_lt (hOtherBefore k)
  refine ⟨tail, otherTail, ?_⟩
  dsimp only
  intro T
  obtain ⟨Q, hQ, hOtherQ, hData⟩ := rank_signed_prefix_cubes_eq_of_guarded_suffixes_at_bases
    hRun.signed hOtherRun.signed hUpper hm hn hbound (by omega : 0 < 2) hprev
    f g hf hg base otherBase hBaseDisjoint hOtherBaseDisjoint c hPrim hNot tail otherTail
    (fun U => by obtain ⟨Q, hQ, _⟩ := hProfiles (U.image f) (hSelected U)
                 exact ⟨Q, by simpa only [Finset.union_comm base (U.image f)] using hQ⟩)
    (fun U => by obtain ⟨Q, hQ, _⟩ := hOtherProfiles (U.image g) (hOtherSelected U)
                 exact ⟨Q, by simpa only [Finset.union_comm otherBase (U.image g)] using hQ⟩)
    hInside P hWord hOtherWord hInitialBase T
  exact ⟨Q, hQ, hOtherQ, hInside T Q hQ, hData⟩

include hRun hOtherRun in
private theorem rank_two_all_neighbor_cost_rows_before_last_of_initial_matching
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    {K : ℕ} (hKN : K + 1 ≤ N) (hKM : K + 1 ≤ M)
    (hOwner : (signedOcc ∅ (Fin.castLE hKN (Fin.last K))).1 =
        (otherSignedOcc ∅ (Fin.castLE hKM (Fin.last K))).1 ∧
      signedRoots ∅ (Fin.castLE hKN (Fin.last K)) = otherSignedRoots ∅ (Fin.castLE hKM (Fin.last
          K)))
    (hInitial : ∀ q : Fin K,
      (signedOcc ∅ (Fin.castLE hKN q.castSucc)).1 = (otherSignedOcc ∅ (Fin.castLE hKM
          q.castSucc)).1 ∧
      (signedOcc ∅ (Fin.castLE hKN q.castSucc)).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM
          q.castSucc)).2.1 ∧
      signedRoots ∅ (Fin.castLE hKN q.castSucc) = otherSignedRoots ∅ (Fin.castLE hKM q.castSucc)) :
    ∀ q : Fin K, ∀ l own right : Bool,
      otherCost (Fin.castLE hKM q.castSucc) l own right =
        cost (Fin.castLE hKN q.castSucc) l own right := by
  classical
  let f : Fin K → Fin N := fun q => Fin.castLE hKN q.castSucc
  let g : Fin K → Fin M := fun q => Fin.castLE hKM q.castSucc
  have hf : StrictMono f := by intro i j hij; exact hij
  have hg : StrictMono g := by intro i j hij; exact hij
  have hBefore (q : Fin K) : f q < Fin.castLE hKN (Fin.last K) := q.isLt
  have hOtherBefore (q : Fin K) : g q < Fin.castLE hKM (Fin.last K) := q.isLt
  have hMoving := rank_two_signed_earlier_prefix_cubes_at_last_bit
    (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
    (hprev := hprev) (f := f) (g := g) (hf := hf) (hg := hg)
    (j := Fin.castLE hKN (Fin.last K)) (otherJ := Fin.castLE hKM (Fin.last K))
    (hBefore := hBefore) (hOtherBefore := hOtherBefore) (hOwner := hOwner) (hInitial := hInitial)
  intro q l own right
  have hCube (T : Finset (Fin (K + 1))) :
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q.castSucc)).2.1 =
        (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q.castSucc)).2.1 ∧
      signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN q.castSucc) =
        otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM q.castSucc) := by
    let U := Finset.univ.filter (fun k : Fin K => k.castSucc ∈ T)
    let turnLast := if Fin.last K ∈ T then true else false
    obtain ⟨tail, otherTail, hAtMask⟩ := hMoving turnLast
    obtain ⟨Q, _hWord, _hOtherWord, _hEnds, hData⟩ := hAtMask U
    have hMaskOld : U.image f ∪ (if turnLast then {Fin.castLE hKN (Fin.last K)} else ∅) =
        T.image (Fin.castLE hKN) := by
      rw [image_prefix_mask_split_last]
      by_cases hLast : Fin.last K ∈ T <;>
        simp only [turnLast, U, f, hLast, ite_true, ite_false, Bool.false_eq_true,
          Finset.union_empty, Finset.union_singleton]
    have hMaskNew : U.image g ∪ (if turnLast then {Fin.castLE hKM (Fin.last K)} else ∅) =
        T.image (Fin.castLE hKM) := by
      rw [image_prefix_mask_split_last]
      by_cases hLast : Fin.last K ∈ T <;>
        simp only [turnLast, U, g, hLast, ite_true, ite_false, Bool.false_eq_true,
          Finset.union_empty, Finset.union_singleton]
    have hCentral := hData q
    simpa only [hMaskOld, hMaskNew, f, g] using hCentral.2
  have hRows := rank_neighbor_rows_eq_of_signed_prefix_cube_at_label
    hRun.signed hOtherRun.signed hRun.tables hOtherRun.tables hKN hKM
    q.castSucc (by have := q.isLt; change q.val + 1 < K + 1; omega) hCube
  exact (hRows.2 own (l, right)).2

include hRun hOtherRun in
private theorem exists_matching_right_admissible_value_or_essential_scan_escape
    {K : ℕ} (hKN : K ≤ N) (hKM : K ≤ M)
    (hRows : ∀ k : Fin K, k.val + 1 < K → ∀ l own q,
      otherCost (Fin.castLE hKM k) l own q = cost (Fin.castLE hKN k) l own q)
    (j : Fin K) (hNext : j.val + 1 < K) (l own bit : Bool)
    (hAllowed : allowedRight (Fin.castLE hKN j) bit) :
    (∃ bit', otherAllowedRight (Fin.castLE hKM j) bit' ∧
      otherCost (Fin.castLE hKM j) l own bit' = cost (Fin.castLE hKN j) l own bit) ∨
    (∃ (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m)),
      ∃ hScan : RankCertificationScanWordHypotheses m n 2 N lengths words signedOcc signedRoots
        j.val t ha bit (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
            else 0)
        g mask W,
      (∀ i k : Fin N, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → interacts i k) ∧
      ((signedOcc mask ⟨j.val + t, hScan.end_bound⟩).2.1.length : ℚ) /
        (lengths ⟨j.val + t, hScan.end_bound⟩ : ℚ) ≤
          (((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence t then 31 else 0) ∧
      K ≤ j.val + t + 1 ∧
      ∀ next : Fin M, Fin.castLE hKM j ⋖ next → otherInteracts (Fin.castLE hKM j) next) := by
  classical
  let oldJ := Fin.castLE hKN j
  let newJ := Fin.castLE hKM j
  have ha : j.val + 1 < N := lt_of_lt_of_le hNext hKN
  have hb : j.val + 1 < M := lt_of_lt_of_le hNext hKM
  let oldNext : Fin N := ⟨j.val + 1, ha⟩
  let newNext : Fin M := ⟨j.val + 1, hb⟩
  have hOldCover : oldJ ⋖ oldNext := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  have hNewCover : newJ ⋖ newNext := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  have hOldRows := rank_winner_certified_irrelevant_rows hRun.signed hRun.tables hRun.policy
  have hNewRows := rank_winner_certified_irrelevant_rows hOtherRun.signed hOtherRun.tables
      hOtherRun.policy
  let pick := (otherMinimum newJ own).2
  have hPick : otherAllowedRight newJ pick := (hOtherRun.minimum_allowed newJ own).2
  have hRow (left side next : Bool) : otherCost newJ left side next = cost oldJ left side next :=
    hRows j hNext left side next
  by_cases hNewEssential : otherInteracts newJ newNext
  · rcases (hRun.policy.right oldJ bit).mp hAllowed with
        hNone | ⟨_hFalse, hNo⟩ | ⟨ha', t, g, mask, W, hScan, hEssential, hLow⟩
    · exact False.elim (hNone oldNext hOldCover)
    · have hFlat : ∀ left side next, cost oldJ left side next = cost oldJ left side false := by
        apply hOldRows.2 oldJ
        intro k hk
        exact hNo k hk
      refine Or.inl ⟨pick, hPick, ?_⟩
      exact (hRow l own pick).trans ((hFlat l own pick).trans (hFlat l own bit).symm)
    · by_cases hInside : j.val + t + 1 < K
      · obtain ⟨g', mask', W', hTargetScan, _hChoices, hTerminal⟩ :=
          exists_rank_certification_scan_on_matching_row_window_of_rows
            hRun.tables hOtherRun.signed hOtherRun.tables j.val j.val t ha' hb bit
            (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0)
            g mask W hScan (by omega)
            (fun q hq hqt left side next => by
              let k : Fin K := ⟨j.val + q, by omega⟩
              exact hRows k (by change j.val + q + 1 < K; omega) left side next)
        have hTargetEdges := rank_certification_scan_essential_edges_of_initial_edge
          hOtherRun.tables otherInteracts
          (fun i k hik hNot => hNewRows.2 i (fun next hNext => by
            have hEq : next = k := hNext.unique_right hik
            simpa only [hEq] using hNot)) newJ hTargetScan
          (fun next hCover => by
            have hEq : next = newNext := hCover.unique_right hNewCover
            simpa only [hEq] using hNewEssential)
        have hTargetAllowed : otherAllowedRight newJ bit := by
          apply (hOtherRun.policy.right newJ bit).mpr
          exact Or.inr (Or.inr ⟨hb, t, g', mask', W', hTargetScan, hTargetEdges,
              hTerminal.trans_le hLow⟩)
        exact Or.inl ⟨bit, hTargetAllowed, hRow l own bit⟩
      · refine Or.inr ⟨ha', t, g, mask, W, hScan, hEssential, hLow, by omega, ?_⟩
        intro next hCover
        have hEq : next = newNext := hCover.unique_right hNewCover
        simpa only [hEq] using hNewEssential
  · have hFlat : ∀ left side next, otherCost newJ left side next = otherCost newJ left side
      false := by
      apply hNewRows.2 newJ
      intro k hk
      have hEq : k = newNext := hk.unique_right hNewCover
      simpa only [hEq] using hNewEssential
    exact Or.inl ⟨pick, hPick, (hFlat l own pick).trans ((hFlat l own bit).symm.trans (hRow l own
        bit))⟩

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
    {K : ℕ} (hKN : K ≤ N) (hKM : K ≤ M)
    (hRows : ∀ k : Fin K, k.val + 1 < K → ∀ l own q,
      otherCost (Fin.castLE hKM k) l own q = cost (Fin.castLE hKN k) l own q)
    (j : Fin K) (hNext : j.val + 1 < K)
    (hLeft : ∀ bit, allowedLeft (Fin.castLE hKN j) bit ↔
      otherAllowedLeft (Fin.castLE hKM j) bit)
    (hBase : (familyOcc ∅ (Fin.castLE hKN j)).1 =
        (otherFamilyOcc ∅ (Fin.castLE hKM j)).1 ∧
      (familyOcc ∅ (Fin.castLE hKN j)).2.1 =
        (otherFamilyOcc ∅ (Fin.castLE hKM j)).2.1 ∧
      familyRoots ∅ (Fin.castLE hKN j) = otherFamilyRoots ∅ (Fin.castLE hKM j))
    (common tailOld tailNew : List (Fin m × Bool))
    (hOldWord : (words {Fin.castLE hKN j}).toWord = common ++ tailOld)
    (hNewWord : (otherWords {Fin.castLE hKM j}).toWord = common ++ tailNew)
    (hInside : (signedOcc {Fin.castLE hKN j} (Fin.castLE hKN j)).1.length +
      (signedOcc {Fin.castLE hKN j} (Fin.castLE hKN j)).2.1.length < common.length)
    (hDistinct : choice j.val ≠ otherChoice j.val)

include hRun hOtherRun hm hn hbound hprev hKN hKM hRows j hNext hLeft hBase common tailOld
    tailNew hOldWord hNewWord hInside hDistinct in
private theorem exists_rank_two_essential_scan_escape_of_distinct_prefix_winner_values :
    (∃ (own : Bool) (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m)),
      ∃ hScan : RankCertificationScanWordHypotheses m n 2 N lengths words signedOcc signedRoots
        j.val t ha own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
            else 0)
        g mask W,
      (∀ i k : Fin N, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → interacts i k) ∧
      ((signedOcc mask ⟨j.val + t, hScan.end_bound⟩).2.1.length : ℚ) /
        (lengths ⟨j.val + t, hScan.end_bound⟩ : ℚ) ≤
          (((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence t then 31 else 0) ∧
      K ≤ j.val + t + 1 ∧
      (∀ next : Fin M, Fin.castLE hKM j ⋖ next → otherInteracts (Fin.castLE hKM j) next) ∧
      ∀ (q : ℕ) (_hq : 1 ≤ q) (hqt : q < t) (T : Finset (Fin N)),
        78 * (signedRoots T ⟨j.val + q, by have := hScan.end_bound; omega⟩).toWord.length ≤
          (signedOcc T ⟨j.val + q, by have := hScan.end_bound; omega⟩).2.1.length) ∨
    (∃ (own : Bool) (ha : j.val + 1 < M) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin M)) (W : FreeGroup (Fin m)),
      ∃ hScan : RankCertificationScanWordHypotheses m n 2 M otherLengths otherWords
        otherSignedOcc otherSignedRoots j.val t ha own
        (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0)
        g mask W,
      (∀ i k : Fin M, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → otherInteracts i k) ∧
      ((otherSignedOcc mask ⟨j.val + t, hScan.end_bound⟩).2.1.length : ℚ) /
        (otherLengths ⟨j.val + t, hScan.end_bound⟩ : ℚ) ≤
          (((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence t then 31 else 0) ∧
      K ≤ j.val + t + 1 ∧
      (∀ next : Fin N, Fin.castLE hKN j ⋖ next → interacts (Fin.castLE hKN j) next) ∧
      ∀ (q : ℕ) (_hq : 1 ≤ q) (hqt : q < t) (T : Finset (Fin M)),
        78 * (otherSignedRoots T ⟨j.val + q, by have := hScan.end_bound; omega⟩).toWord.length ≤
          (otherSignedOcc T ⟨j.val + q, by have := hScan.end_bound; omega⟩).2.1.length) := by
  classical
  let oldJ := Fin.castLE hKN j
  let newJ := Fin.castLE hKM j
  have hcores : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hRow (left own next : Bool) : otherCost newJ left own next = cost oldJ left own next :=
    hRows j hNext left own next
  by_contra hNot
  have hForward (left own bit : Bool) (hAllowed : allowedRight oldJ bit) :
      ∃ bit', otherAllowedRight newJ bit' ∧ otherCost newJ left own bit' = cost oldJ left own
          bit := by
    rcases exists_matching_right_admissible_value_or_essential_scan_escape
      (hRun := hRun) (hOtherRun := hOtherRun) (hKN := hKN) (hKM := hKM) (hRows := hRows)
      (j := j) (hNext := hNext) (l := left) (own := own) (bit := bit) (hAllowed := hAllowed) with
        hValue | ⟨ha, t, g, mask, W, hScan, hEssential, hLow, hEscape, hOtherFirst⟩
    · exact hValue
    · apply False.elim
      apply hNot
      refine Or.inl ⟨bit, ha, t, g, mask, W, hScan, hEssential, hLow, hEscape, hOtherFirst, ?_⟩
      intro q hq hqt T
      let k : Fin N := ⟨j.val + q, by have := hScan.end_bound; omega⟩
      obtain ⟨l, right, hRow⟩ := hRun.tables.exists_row_at_corner T k
      have hHigh := rank_certification_scan_interior_not_marginal hRun.tables hScan q hq hqt
        (rank_certification_marginal_threshold_band hbound (rankCertificationSequence q)).1
        (rank_certification_marginal_threshold_band hbound (rankCertificationSequence q)).2
        l (if k ∈ T then true else false) right
      change 78 ≤ cost k l (if k ∈ T then true else false) right at hHigh
      rw [← hRow] at hHigh
      have hMul := (le_div_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos k) :
        (0 : ℚ) < lengths k)).mp hHigh
      have hNat : 78 * lengths k ≤ (signedOcc T k).2.1.length := by exact_mod_cast hMul
      change 78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length
      rw [(hRun.signed.side T k).period_length]
      exact hNat
  have hBackward (left own bit : Bool) (hAllowed : otherAllowedRight newJ bit) :
      ∃ bit', allowedRight oldJ bit' ∧ cost oldJ left own bit' = otherCost newJ left own bit := by
    rcases exists_matching_right_admissible_value_or_essential_scan_escape
      (hRun := hOtherRun) (hOtherRun := hRun) (hKN := hKM) (hKM := hKN)
      (hRows := fun k hk left side next => (hRows k hk left side next).symm)
      (j := j) (hNext := hNext) (l := left) (own := own) (bit := bit) (hAllowed := hAllowed) with
        hValue | ⟨ha, t, g, mask, W, hScan, hEssential, hLow, hEscape, hOldFirst⟩
    · exact hValue
    · apply False.elim
      apply hNot
      refine Or.inr ⟨bit, ha, t, g, mask, W, hScan, hEssential, hLow, hEscape, hOldFirst, ?_⟩
      intro q hq hqt T
      let k : Fin M := ⟨j.val + q, by have := hScan.end_bound; omega⟩
      obtain ⟨l, right, hRow⟩ := hOtherRun.tables.exists_row_at_corner T k
      have hHigh := rank_certification_scan_interior_not_marginal hOtherRun.tables hScan q hq hqt
        (rank_certification_marginal_threshold_band hbound (rankCertificationSequence q)).1
        (rank_certification_marginal_threshold_band hbound (rankCertificationSequence q)).2
        l (if k ∈ T then true else false) right
      change 78 ≤ otherCost k l (if k ∈ T then true else false) right at hHigh
      rw [← hRow] at hHigh
      have hMul := (le_div_iff₀ (Nat.cast_pos.mpr (hOtherRun.tables.period_pos k) :
        (0 : ℚ) < otherLengths k)).mp hHigh
      have hNat : 78 * otherLengths k ≤ (otherSignedOcc T k).2.1.length := by exact_mod_cast hMul
      change 78 * (otherSignedRoots T k).toWord.length ≤ (otherSignedOcc T k).2.1.length
      rw [(hOtherRun.signed.side T k).period_length]
      exact hNat
  have hValue (own : Bool) : cost oldJ (minimum oldJ own).1 own (minimum oldJ own).2 =
      otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2 := by
    obtain ⟨oldBit, hOldBit, hOldCost⟩ := hBackward (otherMinimum newJ own).1 own
      (otherMinimum newJ own).2 (hOtherRun.minimum_allowed newJ own).2
    obtain ⟨newBit, hNewBit, hNewCost⟩ := hForward (minimum oldJ own).1 own
      (minimum oldJ own).2 (hRun.minimum_allowed oldJ own).2
    have hOldLe := hRun.minimum_le oldJ own ((otherMinimum newJ own).1, oldBit)
      ⟨(hLeft _).mpr (hOtherRun.minimum_allowed newJ own).1, hOldBit⟩
    have hNewLe := hOtherRun.minimum_le newJ own ((minimum oldJ own).1, newBit)
      ⟨(hLeft _).mp (hRun.minimum_allowed oldJ own).1, hNewBit⟩
    dsimp only at hOldLe hNewLe
    rw [hOldCost] at hOldLe
    rw [hNewCost] at hNewLe
    exact le_antisymm hOldLe hNewLe
  have hDirectional (own : Bool) :
      otherCost newJ (otherMinimum newJ own).1 own false - otherCost newJ false own false =
        cost oldJ (minimum oldJ own).1 own false - cost oldJ false own false := by
    obtain ⟨right, hRight, hRightValue⟩ := hForward false own (minimum oldJ own).2
      (hRun.minimum_allowed oldJ own).2
    exact (directional_minimum_differences_eq_of_attained_full_value
      (fun l q => cost oldJ l own q) (fun l q => otherCost newJ l own q)
      (hRun.tables.rectangle oldJ own) (hOtherRun.tables.rectangle newJ own)
      (otherAllowedLeft newJ) (otherAllowedRight newJ) (minimum oldJ own) (otherMinimum newJ own)
      (false, false) (hOtherRun.minimum_allowed newJ own) (hOtherRun.minimum_le newJ own)
      (hRow false own false) (hValue own).symm
      ⟨(minimum oldJ own).1, (hLeft _).mp (hRun.minimum_allowed oldJ own).1,
        by simp only [hRow]⟩
      ⟨right, hRight, by rw [hRightValue, hRow]⟩).1
  have hTie (htie : cost oldJ (minimum oldJ false).1 false (minimum oldJ false).2 =
      cost oldJ (minimum oldJ true).1 true (minimum oldJ true).2) :
      choice j.val = otherChoice j.val := by
    have hPeriod : lengths oldJ = otherLengths newJ := by
      rw [← (hRun.family.stage ∅).period_length oldJ (by simp),
        ← (hOtherRun.family.stage ∅).period_length newJ (by simp), hBase.2.2]
    obtain ⟨removedF, removedRightF, capF, rightF, midF, pF, d₁F, d₂F, d₃F, eF, tailF,
      hF, hremF, _hremRightF, hcapF, _hrawF, hbodyF, hlongF,
      _hremShortF, _hremRightShortF, _hcapShortF, _hcapRightShortF, _hcircleF,
      _hsourceLengthF, hRawPeriod, hRawLong⟩ :=
      exists_rank_winner_profile_corner_caps hRun.family hRun.signed hm hn hbound (by omega)
        hcores ∅ oldJ (Finset.notMem_empty oldJ)
    obtain ⟨removedG, removedRightG, capG, rightG, midG, pG, d₁G, d₂G, d₃G, eG, tailG,
      hG, hremG, _hremRightG, hcapG, _hrawG, hbodyG, hlongG,
      _hremShortG, _hremRightShortG, _hcapShortG, _hcapRightShortG, _hcircleG,
      _hsourceLengthG, _hRawPeriodG, _hRawLongG⟩ :=
      exists_rank_winner_profile_corner_caps hOtherRun.family hOtherRun.signed hm hn hbound
          (by omega)
        hcores ∅ newJ (Finset.notMem_empty newJ)
    simp only [Finset.insert_empty] at hF hcapF hbodyF hG hcapG hbodyG
    have hRootLength := (hRun.family.stage ∅).period_length oldJ (by simp)
    have hSourceLeft : (familyOcc ∅ oldJ).1 = (otherFamilyOcc ∅ newJ).1 := hBase.1
    have hSourceBody : (familyOcc ∅ oldJ).2.1 = (otherFamilyOcc ∅ newJ).2.1 := hBase.2.1
    have hSourceRoot : familyRoots ∅ oldJ = otherFamilyRoots ∅ newJ := hBase.2.2
    have hG' : RankComplementDiagramHypotheses m n 2 (familyOcc ∅ oldJ).1
        ((familyRoots ∅ oldJ ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ oldJ).2.1).toWord
        (otherWords {newJ}) pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ)
        midG tailG (otherSignedOcc {newJ} newJ) (lengths oldJ) := by
      simpa only [← hSourceLeft, ← hSourceBody, ← hSourceRoot, ← hPeriod] using hG
    have hInverseRel : (familyRoots ∅ oldJ)⁻¹ ^ n ∈ relators n 2 := by
      simpa only [inv_pow] using relators_inv_of_core n 2 (by omega) (by omega) hcores
        (familyRoots ∅ oldJ ^ n) ((hRun.family.stage ∅).relator oldJ (by simp))
    have hDisplacement : capF.length + removedG.length = capG.length + removedF.length := by
      rw [hremF, hremG]
      apply rank_complement_diagram_prefix_cut_displacement_eq m n hm hn hbound 2 (by omega)
        hcores (familyRoots ∅ oldJ)⁻¹ hInverseRel
        (familyOcc ∅ oldJ).1
        ((familyRoots ∅ oldJ ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ oldJ).2.1).toWord
        n hRawPeriod
        (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hRootLength] using hRawLong)
        (words {oldJ}) (otherWords {newJ})
        (hOtherRun.signed.side {newJ} newJ).canonical common tailOld tailNew hOldWord hNewWord
        pF d₁F d₂F d₃F eF (signedRoots {oldJ} oldJ)
        pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ)
        midF tailF midG tailG (signedOcc {oldJ} oldJ) (otherSignedOcc {newJ} newJ)
        (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hRootLength] using hF)
        (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hRootLength] using hG')
        hInside capF capG hcapF hcapG
    exact rank_winner_local_tied_label_decision_of_minimum_values
      m n hm hn hbound 2 (by omega) triangles hprev A B N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
      otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
          otherSideCoreRoots
      otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
      choice otherChoice hRun hOtherRun oldJ newJ hPeriod hBase.2.2 hValue hDirectional
      removedF capF rightF midF pF d₁F d₂F d₃F eF tailF hF hremF hcapF hbodyF hlongF
      removedG capG rightG midG pG d₁G d₂G d₃G eG tailG hG hremG hcapG hbodyG hlongG
      hDisplacement htie
  exact hDistinct (bool_winner_agreement_of_matching_profiles
    (fun own => cost oldJ (minimum oldJ own).1 own (minimum oldJ own).2)
    (fun own => otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2)
    (choice j.val) (otherChoice j.val) hValue (hRun.winner oldJ) (hOtherRun.winner newJ) hTie)

end

include hRun hOtherRun in
private theorem rank_two_prefix_winner_choices_eq_of_closed_boundary
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
    {K : ℕ} (hKN : K ≤ N) (hKM : K ≤ M)
    (hRows : ∀ k : Fin K, k.val + 1 < K → ∀ l own q,
      otherCost (Fin.castLE hKM k) l own q = cost (Fin.castLE hKN k) l own q)
    (hFalseRows : ∀ k : Fin K, ∀ l own,
      otherCost (Fin.castLE hKM k) l own false = cost (Fin.castLE hKN k) l own false)
    (hEdges : ∀ i k : Fin K, interacts (Fin.castLE hKN i) (Fin.castLE hKN k) ↔
      otherInteracts (Fin.castLE hKM i) (Fin.castLE hKM k))
    (j : Fin K)
    (hBase : (familyOcc ∅ (Fin.castLE hKN j)).1 =
        (otherFamilyOcc ∅ (Fin.castLE hKM j)).1 ∧
      (familyOcc ∅ (Fin.castLE hKN j)).2.1 =
        (otherFamilyOcc ∅ (Fin.castLE hKM j)).2.1 ∧
      familyRoots ∅ (Fin.castLE hKN j) = otherFamilyRoots ∅ (Fin.castLE hKM j))
    (common tailOld tailNew : List (Fin m × Bool))
    (hOldWord : (words {Fin.castLE hKN j}).toWord = common ++ tailOld)
    (hNewWord : (otherWords {Fin.castLE hKM j}).toWord = common ++ tailNew)
    (hInside : (signedOcc {Fin.castLE hKN j} (Fin.castLE hKN j)).1.length +
      (signedOcc {Fin.castLE hKN j} (Fin.castLE hKN j)).2.1.length < common.length)
    (hClosedOld : ∀ i k : Fin N, i ⋖ k → i.val < K → K ≤ k.val → ¬interacts i k)
    (hClosedNew : ∀ i k : Fin M, i ⋖ k → i.val < K → K ≤ k.val → ¬otherInteracts i k) :
    choice j.val = otherChoice j.val := by
  classical
  let oldJ := Fin.castLE hKN j
  let newJ := Fin.castLE hKM j
  have hcores : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hFlatOld (k : Fin K) (hLast : k.val + 1 = K) (l own q : Bool) :
      cost (Fin.castLE hKN k) l own q = cost (Fin.castLE hKN k) l own false := by
    apply (rank_winner_certified_irrelevant_rows hRun.signed hRun.tables hRun.policy).2
      (Fin.castLE hKN k)
    intro next hCover
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hCover)
    change k.val + 1 = next.val at hStep
    exact hClosedOld (Fin.castLE hKN k) next hCover k.isLt (by omega)
  have hFlatNew (k : Fin K) (hLast : k.val + 1 = K) (l own q : Bool) :
      otherCost (Fin.castLE hKM k) l own q = otherCost (Fin.castLE hKM k) l own false := by
    apply (rank_winner_certified_irrelevant_rows hOtherRun.signed hOtherRun.tables
        hOtherRun.policy).2
      (Fin.castLE hKM k)
    intro next hCover
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hCover)
    change k.val + 1 = next.val at hStep
    exact hClosedNew (Fin.castLE hKM k) next hCover k.isLt (by omega)
  have hAllRows (k : Fin K) (l own q : Bool) :
      otherCost (Fin.castLE hKM k) l own q = cost (Fin.castLE hKN k) l own q := by
    by_cases hNext : k.val + 1 < K
    · exact hRows k hNext l own q
    · have hLast : k.val + 1 = K := by have := k.isLt; omega
      exact (hFlatNew k hLast l own q).trans
        ((hFalseRows k l own).trans (hFlatOld k hLast l own q).symm)
  have hRowAtJ (l own q : Bool) : otherCost newJ l own q = cost oldJ l own q :=
    hAllRows j l own q
  have hLeft (bit : Bool) : allowedLeft oldJ bit ↔ otherAllowedLeft newJ bit := by
    constructor
    · exact rank_left_allowed_of_matching_complete_prefix_at_any_label
        hOtherRun.signed hRun.tables hOtherRun.tables hm hn hbound (by omega) hcores
        hOtherRun.family rankCertificationSequence interacts otherInteracts allowedLeft allowedRight
        otherAllowedLeft otherAllowedRight hRun.policy hOtherRun.policy hKN hKM hRows hEdges j bit
    · exact rank_left_allowed_of_matching_complete_prefix_at_any_label
        hRun.signed hOtherRun.tables hRun.tables hm hn hbound (by omega) hcores
        hRun.family rankCertificationSequence otherInteracts interacts otherAllowedLeft
            otherAllowedRight
        allowedLeft allowedRight hOtherRun.policy hRun.policy hKM hKN
        (fun k hk l own q => (hRows k hk l own q).symm)
        (fun i k => (hEdges i k).symm) j bit
  have hRight (hNext : j.val + 1 < K) (bit : Bool) :
      allowedRight oldJ bit ↔ otherAllowedRight newJ bit := by
    constructor
    · exact rank_right_allowed_of_matching_prefix_with_closed_boundary
        hOtherRun.signed hRun.tables hOtherRun.tables rankCertificationSequence
        interacts otherInteracts allowedLeft allowedRight otherAllowedLeft otherAllowedRight
        hRun.policy hOtherRun.policy hKN hKM hAllRows hEdges j hNext bit hClosedOld
    · exact rank_right_allowed_of_matching_prefix_with_closed_boundary
        hRun.signed hOtherRun.tables hRun.tables rankCertificationSequence
        otherInteracts interacts otherAllowedLeft otherAllowedRight allowedLeft allowedRight
        hOtherRun.policy hRun.policy hKM hKN (fun k l own q => (hAllRows k l own q).symm)
        (fun i k => (hEdges i k).symm) j hNext bit hClosedNew
  have hOldFalse (hLast : j.val + 1 = K) : allowedRight oldJ false := by
    apply (hRun.policy.right oldJ false).mpr
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    intro next hCover
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hCover)
    change j.val + 1 = next.val at hStep
    exact hClosedOld oldJ next hCover j.isLt (by omega)
  have hNewFalse (hLast : j.val + 1 = K) : otherAllowedRight newJ false := by
    apply (hOtherRun.policy.right newJ false).mpr
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    intro next hCover
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hCover)
    change j.val + 1 = next.val at hStep
    exact hClosedNew newJ next hCover j.isLt (by omega)
  have hMinima :
      (∀ own, cost oldJ (minimum oldJ own).1 own (minimum oldJ own).2 =
        otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2) ∧
      ∀ own, otherCost newJ (otherMinimum newJ own).1 own false - otherCost newJ false own false =
        cost oldJ (minimum oldJ own).1 own false - cost oldJ false own false := by
    by_cases hNext : j.val + 1 < K
    · have hValue (own : Bool) : cost oldJ (minimum oldJ own).1 own (minimum oldJ own).2 =
          otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2 := by
        have hOld := hRun.minimum_le oldJ own (otherMinimum newJ own)
          ⟨(hLeft _).mpr (hOtherRun.minimum_allowed newJ own).1,
            (hRight hNext _).mpr (hOtherRun.minimum_allowed newJ own).2⟩
        have hNew := hOtherRun.minimum_le newJ own (minimum oldJ own)
          ⟨(hLeft _).mp (hRun.minimum_allowed oldJ own).1,
            (hRight hNext _).mp (hRun.minimum_allowed oldJ own).2⟩
        simp only [hRowAtJ] at hNew ⊢
        exact le_antisymm hOld hNew
      refine ⟨hValue, ?_⟩
      intro own
      exact (directional_minimum_differences_eq_of_attained_full_value
        (fun l q => cost oldJ l own q) (fun l q => otherCost newJ l own q)
        (hRun.tables.rectangle oldJ own) (hOtherRun.tables.rectangle newJ own)
        (otherAllowedLeft newJ) (otherAllowedRight newJ) (minimum oldJ own) (otherMinimum newJ own)
        (false, false) (hOtherRun.minimum_allowed newJ own) (hOtherRun.minimum_le newJ own)
        (hAllRows j false own false) (hValue own).symm
        ⟨(minimum oldJ own).1, (hLeft _).mp (hRun.minimum_allowed oldJ own).1,
          by simp only [hRowAtJ]⟩
        ⟨(minimum oldJ own).2, (hRight hNext _).mp (hRun.minimum_allowed oldJ own).2,
          by simp only [hRowAtJ]⟩).1
    · have hLast : j.val + 1 = K := by have := j.isLt; omega
      exact minimum_profiles_and_left_differences_eq_of_flat_right_rows
        (cost oldJ) (otherCost newJ) (allowedLeft oldJ) (allowedRight oldJ)
        (otherAllowedLeft newJ) (otherAllowedRight newJ) (minimum oldJ) (otherMinimum newJ)
        (hRun.minimum_le oldJ) (hOtherRun.minimum_le newJ)
        (fun own => (hRun.minimum_allowed oldJ own).1)
        (fun own => (hOtherRun.minimum_allowed newJ own).1) hLeft
        (hOldFalse hLast) (hNewFalse hLast)
        (fun l own => (hFalseRows j l own).symm) (hFlatOld j hLast) (hFlatNew j hLast)
  obtain ⟨hValue, hDirectional⟩ := hMinima
  apply bool_winner_agreement_of_matching_profiles
    (fun own => cost oldJ (minimum oldJ own).1 own (minimum oldJ own).2)
    (fun own => otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2)
    (choice j.val) (otherChoice j.val) hValue (hRun.winner oldJ) (hOtherRun.winner newJ)
  intro hTie
  have hPeriod : lengths oldJ = otherLengths newJ := by
    rw [← (hRun.family.stage ∅).period_length oldJ (by simp),
      ← (hOtherRun.family.stage ∅).period_length newJ (by simp), hBase.2.2]
  obtain ⟨removedF, removedRightF, capF, rightF, midF, pF, d₁F, d₂F, d₃F, eF, tailF,
    hF, hremF, _hremRightF, hcapF, _hrawF, hbodyF, hlongF,
    _hremShortF, _hremRightShortF, _hcapShortF, _hcapRightShortF, _hcircleF,
    _hsourceLengthF, hRawPeriod, hRawLong⟩ :=
    exists_rank_winner_profile_corner_caps hRun.family hRun.signed hm hn hbound (by omega)
      hcores ∅ oldJ (Finset.notMem_empty oldJ)
  obtain ⟨removedG, removedRightG, capG, rightG, midG, pG, d₁G, d₂G, d₃G, eG, tailG,
    hG, hremG, _hremRightG, hcapG, _hrawG, hbodyG, hlongG,
    _hremShortG, _hremRightShortG, _hcapShortG, _hcapRightShortG, _hcircleG,
    _hsourceLengthG, _hRawPeriodG, _hRawLongG⟩ :=
    exists_rank_winner_profile_corner_caps hOtherRun.family hOtherRun.signed hm hn hbound (by omega)
      hcores ∅ newJ (Finset.notMem_empty newJ)
  simp only [Finset.insert_empty] at hF hcapF hbodyF hG hcapG hbodyG
  have hRootLength := (hRun.family.stage ∅).period_length oldJ (by simp)
  have hSourceLeft : (familyOcc ∅ oldJ).1 = (otherFamilyOcc ∅ newJ).1 := hBase.1
  have hSourceBody : (familyOcc ∅ oldJ).2.1 = (otherFamilyOcc ∅ newJ).2.1 := hBase.2.1
  have hSourceRoot : familyRoots ∅ oldJ = otherFamilyRoots ∅ newJ := hBase.2.2
  have hG' : RankComplementDiagramHypotheses m n 2 (familyOcc ∅ oldJ).1
      ((familyRoots ∅ oldJ ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ oldJ).2.1).toWord
      (otherWords {newJ}) pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ)
      midG tailG (otherSignedOcc {newJ} newJ) (lengths oldJ) := by
    simpa only [← hSourceLeft, ← hSourceBody, ← hSourceRoot, ← hPeriod] using hG
  have hInverseRel : (familyRoots ∅ oldJ)⁻¹ ^ n ∈ relators n 2 := by
    simpa only [inv_pow] using relators_inv_of_core n 2 (by omega) (by omega) hcores
      (familyRoots ∅ oldJ ^ n) ((hRun.family.stage ∅).relator oldJ (by simp))
  have hDisplacement : capF.length + removedG.length = capG.length + removedF.length := by
    rw [hremF, hremG]
    apply rank_complement_diagram_prefix_cut_displacement_eq m n hm hn hbound 2 (by omega)
      hcores (familyRoots ∅ oldJ)⁻¹ hInverseRel
      (familyOcc ∅ oldJ).1
      ((familyRoots ∅ oldJ ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ oldJ).2.1).toWord
      n hRawPeriod
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hRootLength] using hRawLong)
      (words {oldJ}) (otherWords {newJ})
      (hOtherRun.signed.side {newJ} newJ).canonical common tailOld tailNew hOldWord hNewWord
      pF d₁F d₂F d₃F eF (signedRoots {oldJ} oldJ)
      pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ)
      midF tailF midG tailG (signedOcc {oldJ} oldJ) (otherSignedOcc {newJ} newJ)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hRootLength] using hF)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hRootLength] using hG')
      hInside capF capG hcapF hcapG
  exact rank_winner_local_tied_label_decision_of_minimum_values
    m n hm hn hbound 2 (by omega) triangles hprev A B N M
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
    otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
    otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
        otherSideCoreRoots
    otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
    choice otherChoice hRun hOtherRun oldJ newJ hPeriod hBase.2.2 hValue hDirectional
    removedF capF rightF midF pF d₁F d₂F d₃F eF tailF hF hremF hcapF hbodyF hlongF
    removedG capG rightG midG pG d₁G d₂G d₃G eG tailG hG hremG hcapG hbodyG hlongG
    hDisplacement hTie

include hRun in
private theorem rank_two_two_held_faces_preserve_cropped_middle_gap
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) A)
    (base : Finset (Fin N)) (i j : Fin N) (hi : i ∉ base) (hj : j ∉ base) (hij : i < j)
    (hLeftLong : 47 * (signedRoots base i).toWord.length ≤ (signedOcc base i).2.1.length)
    (hRightLong : 47 * (signedRoots base j).toWord.length ≤ (signedOcc base j).2.1.length)
    (Q : List (Fin m × Bool))
    (hBaseGaps : ∀ G : List (Fin m × Bool),
      (signedOcc base j).1 = (signedOcc base i).1 ++ (signedOcc base i).2.1 ++ G →
      ∃ P Z S : List (Fin m × Bool), G = P ++ Z ++ S ∧
        (∃ letter : Fin m × Bool, P = List.replicate P.length letter) ∧
        Z <:+: Q ∧ (∃ letter : Fin m × Bool, S = List.replicate S.length letter))
    (selected : Finset (Fin N)) (hSelected : selected ⊆ {i, j})
    (G : List (Fin m × Bool))
    (hGap : (signedOcc (base ∪ selected) j).1 =
      (signedOcc (base ∪ selected) i).1 ++ (signedOcc (base ∪ selected) i).2.1 ++ G) :
    ∃ P Z S : List (Fin m × Bool), G = P ++ Z ++ S ∧
      (∃ letter : Fin m × Bool, P = List.replicate P.length letter) ∧
      Z <:+: Q ∧ (∃ letter : Fin m × Bool, S = List.replicate S.length letter) := by
  classical
  have hSingleI (M : List (Fin m × Bool))
      (hM : (signedOcc (insert i base) j).1 =
        (signedOcc (insert i base) i).1 ++ (signedOcc (insert i base) i).2.1 ++ M) :=
    actual_rank_two_signed_face_cropped_middle_gap hm hn hbound hprev hRun.family hRun.signed
      base i j hi hij hRightLong Q hBaseGaps M hM
  have hSingleJ (M : List (Fin m × Bool))
      (hM : (signedOcc (insert j base) j).1 =
        (signedOcc (insert j base) i).1 ++ (signedOcc (insert j base) i).2.1 ++ M) :=
    actual_rank_two_signed_face_cropped_middle_gap_left hm hn hbound hprev hRun.family hRun.signed
      base i j hj hij hLeftLong Q hBaseGaps M hM
  have hjNot : j ∉ insert i base := by
    simp only [Finset.mem_insert]
    exact not_or_intro (ne_of_gt hij) hj
  have hProcessedI := (prepared_rank_two_mark_lengths
      hRun.toRankWinnerComparisonDataHypotheses hbound hSmall (insert i base) i
      (Finset.mem_insert_self i base)).1
  have hBoth (M : List (Fin m × Bool))
      (hM : (signedOcc (insert j (insert i base)) j).1 =
        (signedOcc (insert j (insert i base)) i).1 ++
          (signedOcc (insert j (insert i base)) i).2.1 ++ M) :=
    actual_rank_two_signed_face_cropped_middle_gap_left hm hn hbound hprev hRun.family hRun.signed
      (insert i base) i j hjNot hij hProcessedI Q hSingleI M hM
  by_cases hiSelected : i ∈ selected
  · by_cases hjSelected : j ∈ selected
    · have hPair : selected = {i, j} := Finset.Subset.antisymm hSelected (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hiSelected
        · exact hjSelected)
      apply hBoth G
      simpa only [hPair, Finset.union_insert, Finset.union_singleton, Finset.insert_comm] using hGap
    · have hSingle : selected = {i} := Finset.Subset.antisymm (by
        intro k hk
        have hkPair := hSelected hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkPair
        rcases hkPair with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact False.elim (hjSelected hk)) (Finset.singleton_subset_iff.mpr hiSelected)
      apply hSingleI G
      simpa only [hSingle, Finset.union_singleton] using hGap
  · by_cases hjSelected : j ∈ selected
    · have hSingle : selected = {j} := Finset.Subset.antisymm (by
        intro k hk
        have hkPair := hSelected hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkPair
        rcases hkPair with rfl | rfl
        · exact False.elim (hiSelected hk)
        · exact Finset.mem_singleton_self _) (Finset.singleton_subset_iff.mpr hjSelected)
      apply hSingleJ G
      simpa only [hSingle, Finset.union_singleton] using hGap
    · have hEmpty : selected = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        have hkPair := hSelected hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkPair
        rcases hkPair with rfl | rfl
        · exact hiSelected hk
        · exact hjSelected hk
      apply hBaseGaps G
      simpa only [hEmpty, Finset.union_empty] using hGap

include hRun in
private theorem rank_two_gap_eq_iff_of_face_outside_pair
    (T : Finset (Fin N)) (i j k : Fin N) (hij : i < j) (hk : k ∉ T)
    (hOutside : k < i ∨ j < k) (G : List (Fin m × Bool)) :
    ((signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G ↔
      (signedOcc (insert k T) j).1 = (signedOcc (insert k T) i).1 ++
        (signedOcc (insert k T) i).2.1 ++ G) := by
  have hTailGap (U : Finset (Fin N)) :
      (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ G ↔
        (signedOcc U i).2.2 = G ++ (signedOcc U j).2.1 ++ (signedOcc U j).2.2 := by
    have hWordI := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp
      (hRun.signed.side U i).maximal).2.1
    have hWordJ := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp
      (hRun.signed.side U j).maximal).2.1
    constructor
    · intro hGap
      apply List.append_cancel_left (as := (signedOcc U i).1 ++ (signedOcc U i).2.1)
      simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
    · intro hGap
      apply List.append_cancel_right (bs := (signedOcc U j).2.1 ++ (signedOcc U j).2.2)
      simpa only [hGap, List.append_assoc] using hWordJ.symm.trans hWordI
  rcases hOutside with hki | hjk
  · have hkj := hki.trans hij
    have hNonedge : ¬(k.val + 1 = j.val ∨ j.val + 1 = k.val) := by
      intro hEdge
      change k.val < i.val at hki
      change i.val < j.val at hij
      omega
    have hFaceI := hRun.signed.face T k hk i (ne_of_gt hki)
    have hFaceJ := hRun.signed.face T k hk j (ne_of_gt hkj)
    rw [hTailGap T, hTailGap (insert k T), (hFaceI.after_context hki).1,
      (hFaceJ.after_context hkj).1, (hFaceJ.noninteracting hNonedge).1]
  · have hik := hij.trans hjk
    have hNonedge : ¬(k.val + 1 = i.val ∨ i.val + 1 = k.val) := by
      intro hEdge
      change i.val < j.val at hij
      change j.val < k.val at hjk
      omega
    have hFaceI := hRun.signed.face T k hk i (ne_of_lt hik)
    have hFaceJ := hRun.signed.face T k hk j (ne_of_lt hjk)
    rw [(hFaceI.before_context hik).1, (hFaceJ.before_context hjk).1,
      (hFaceI.noninteracting hNonedge).1]

include hRun in
theorem rank_two_cropped_middle_gap_of_no_processed_internal_label
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) A)
    (T : Finset (Fin N)) (i j : Fin N) (hij : i < j)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k) (Q : List (Fin m × Bool))
    (hSourceGaps : ∀ G : List (Fin m × Bool),
      (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ G →
      ∃ P Z S : List (Fin m × Bool), G = P ++ Z ++ S ∧
        (∃ letter : Fin m × Bool, P = List.replicate P.length letter) ∧
        Z <:+: Q ∧ (∃ letter : Fin m × Bool, S = List.replicate S.length letter))
    (G : List (Fin m × Bool))
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G) :
    ∃ P Z S : List (Fin m × Bool), G = P ++ Z ++ S ∧
      (∃ letter : Fin m × Bool, P = List.replicate P.length letter) ∧
      Z <:+: Q ∧ (∃ letter : Fin m × Bool, S = List.replicate S.length letter) := by
  classical
  let selected := T.filter (fun k => k = i ∨ k = j)
  have hSelected : selected ⊆ {i, j} := by
    intro k hk
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hk).2
  have hLocal := finite_subset_locality (fun k : Fin N => k = i ∨ k = j) T
    (fun U => (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ G)
    (fun U _ k hk hNot => by
      have hOutside : k < i ∨ j < k := by
        rcases hNoInterior k (Finset.mem_sdiff.mp hk).1 with hki | hjk
        · exact Or.inl (lt_of_le_of_ne hki (fun h => hNot (Or.inl h)))
        · exact Or.inr (lt_of_le_of_ne hjk (fun h => hNot (Or.inr h.symm)))
      exact propext (rank_two_gap_eq_iff_of_face_outside_pair (hRun := hRun)
        (T := U) (i := i) (j := j) (k := k) (hij := hij)
        (hk := (Finset.mem_sdiff.mp hk).2) (hOutside := hOutside) (G := G)).symm)
    T (Finset.Subset.refl T)
  have hPairGap : (signedOcc selected j).1 =
      (signedOcc selected i).1 ++ (signedOcc selected i).2.1 ++ G := by
    rw [← hLocal]
    exact hGap
  have hOriginalLong (k : Fin N) :
      47 * (signedRoots ∅ k).toWord.length ≤ (signedOcc ∅ k).2.1.length := by
    have hOriginal := (hRun.signed.side ∅ k).unprocessed (Finset.notMem_empty k)
    have hPeriod := (hRun.family.stage ∅).period_length k (by simp)
    have hBound := (Nat.mul_le_mul_right (lengths k) (by omega : 47 ≤ 78)).trans
      (hRun.family.original_bounds k).1
    simpa only [hOriginal.1, hOriginal.2, hPeriod] using hBound
  apply rank_two_two_held_faces_preserve_cropped_middle_gap (hRun := hRun)
    (hm := hm) (hn := hn) (hbound := hbound) (hprev := hprev) (hSmall := hSmall)
    (base := ∅) (i := i) (j := j) (hi := Finset.notMem_empty i)
    (hj := Finset.notMem_empty j) (hij := hij)
    (hLeftLong := hOriginalLong i) (hRightLong := hOriginalLong j)
    (Q := Q) (hBaseGaps := hSourceGaps) (selected := selected)
    (hSelected := hSelected) (G := G)
  simpa only [Finset.empty_union] using hPairGap

include hRun in
private theorem exists_rank_two_perimeter_between_essential_adjacent_sides
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) A)
    (i j : Fin N) (hCover : i ⋖ j) (hEssential : interacts i j)
    (T : Finset (Fin N)) (outsideLeft v outsideRight : List (Fin m × Bool))
    (hWord : (words T).toWord = outsideLeft ++ v ++ outsideRight)
    (hStart : (signedOcc T i).1.length ≤ outsideLeft.length)
    (hEnd : outsideLeft.length + v.length ≤
      (signedOcc T j).1.length + (signedOcc T j).2.1.length) :
    ∃ L u W₀ D z E W₁ w R : List (Fin m × Bool),
      RankTwoCorrectionPerimeterHypotheses m n (words T) v L u W₀ D z E W₁ w R
        (fun B => ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
          H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
          triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧
          (B <:+: d₁.toWord ∨ B <:+: d₂.toWord ∨ B <:+: d₃.toWord)) := by
  classical
  let Li := (signedOcc T i).1
  let ui := (signedOcc T i).2.1
  let Ri := (signedOcc T i).2.2
  let Lj := (signedOcc T j).1
  let uj := (signedOcc T j).2.1
  let Rj := (signedOcc T j).2.2
  have hI := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (hRun.signed.side T i).maximal).2.1
  have hJ := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (hRun.signed.side T j).maximal).2.1
  change (words T).toWord = Li ++ ui ++ Ri at hI
  change (words T).toWord = Lj ++ uj ++ Rj at hJ
  obtain ⟨Ki, hPeriodI⟩ := (hRun.signed.side T i).fractional
  obtain ⟨Kj, hPeriodJ⟩ := (hRun.signed.side T j).fractional
  have hStartOrder : Li.length < Lj.length := hRun.signed.ordered T hCover.lt
  have hEndOrder : Li.length + ui.length < Lj.length + uj.length :=
    (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hRun.signed.side T
        i).maximal).end_lt_of_start_lt (words T) Li ui Ri Lj uj Rj
      (hRun.signed.side T j).maximal hStartOrder
  have hPieces : ∃ u G : List (Fin m × Bool),
      (words T).toWord = Li ++ u ++ G ++ uj ++ Rj ∧
      v <:+: u ++ G ++ uj ∧ u <:+: ui ∧
      ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
        H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
        triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧ G <:+: d₃.toWord := by
    by_cases hDisjoint : Li.length + ui.length ≤ Lj.length
    · have hPrefixI : Li ++ ui <+: (words T).toWord := ⟨Ri, hI.symm⟩
      have hPrefixJ : Lj <+: (words T).toWord := ⟨uj ++ Rj, by
        simpa only [List.append_assoc] using hJ.symm⟩
      obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le hPrefixI hPrefixJ
        (by simpa only [List.length_append] using hDisjoint)
      have hGap : Lj = Li ++ ui ++ G := hG.symm
      have hSpan : (words T).toWord = Li ++ (ui ++ G ++ uj) ++ Rj := by
        simpa only [hGap, List.append_assoc] using hJ
      have hV := isInfix_of_literal_interval_containment
        (words T).toWord outsideLeft v outsideRight Li (ui ++ G ++ uj) Rj
        hWord hSpan hStart (by
          have hGapLength := congrArg List.length hGap
          simp only [List.length_append] at hGapLength ⊢
          change outsideLeft.length + v.length ≤ Lj.length + uj.length at hEnd
          omega)
      obtain ⟨H, K, p, q, X, d₁, d₂, d₃, hH, hK, hSelected, hCap⟩ :=
        exists_selected_rank_one_cap_for_essential_rank_two_gap
          hRun.toRankWinnerComparisonDataHypotheses hbound hSmall hm hn hprev i j hCover
              hEssential T G hGap
      exact ⟨ui, G, by simpa only [List.append_assoc] using hSpan, hV, List.infix_refl _,
        H, K, p, q, X, d₁, d₂, d₃, hH, hK, hSelected, hCap⟩
    · obtain ⟨s, c, t, hL, hBodyI, _hBodyJ, _hRight⟩ :=
        exists_pieces_of_crossing_literal_intervals (words T).toWord Li ui Ri Lj uj Rj
          hI hJ hStartOrder.le hEndOrder.le (by omega)
      have hSpan : (words T).toWord = Li ++ (s ++ [] ++ uj) ++ Rj := by
        simpa only [hL, List.append_nil, List.append_assoc] using hJ
      have hV := isInfix_of_literal_interval_containment
        (words T).toWord outsideLeft v outsideRight Li (s ++ [] ++ uj) Rj
        hWord hSpan hStart (by
          have hLeftLength := congrArg List.length hL
          simp only [List.length_append, List.length_nil] at hLeftLength ⊢
          change outsideLeft.length + v.length ≤ Lj.length + uj.length at hEnd
          omega)
      have hone := one_mem_canonicalWords_of_core (hprev 1 le_rfl).toRankCoreHypotheses
      generalize hSelected : triangles 1 (1 : FreeGroup (Fin m)) 1 = tuple
      obtain ⟨p, q, X, d₁, d₂, d₃⟩ := tuple
      exact ⟨s, [], by simpa only [List.append_assoc] using hSpan, hV,
        (show s <+: ui from ⟨c, hBodyI.symm⟩).isInfix,
        1, 1, p, q, X, d₁, d₂, d₃, hone, hone, hSelected, List.nil_infix⟩
  obtain ⟨u, G, hSpan, hV, hU, H, K, p, q, X, d₁, d₂, d₃,
    hH, hK, hSelected, hCap⟩ := hPieces
  refine ⟨Li, u, G, [], [], [], [], uj, Rj, ?_⟩
  refine ⟨by simpa only [List.append_nil, List.nil_append, List.append_assoc] using hSpan,
    by simpa only [List.append_nil, List.nil_append, List.append_assoc] using hV, ?_, ?_⟩
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl
    · exact ⟨signedRoots T i, Ki, (hRun.signed.side T i).relator, hU.trans hPeriodI.isInfix⟩
    · exact ⟨signedRoots T i, 0, (hRun.signed.side T i).relator, List.nil_infix⟩
    · exact ⟨signedRoots T j, Kj, (hRun.signed.side T j).relator, hPeriodJ.isInfix⟩
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    refine ⟨H, K, p, q, X, d₁, d₂, d₃, hH, hK, hSelected, Or.inr (Or.inr ?_)⟩
    rcases hB with rfl | rfl | rfl | rfl
    · exact hCap
    · exact List.nil_infix
    · exact List.nil_infix
    · exact List.nil_infix

include hRun in
private theorem exists_rank_two_perimeter_inside_essential_chain
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) A)
    (a b : Fin N) (hab : a ≤ b) (T : Finset (Fin N))
    (hChain : ∀ i j : Fin N, i ⋖ j → a ≤ i → j ≤ b → interacts i j)
    (hLarge : ∀ k : Fin N, a < k → k < b →
      78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length)
    (outsideLeft v outsideRight : List (Fin m × Bool))
    (hWord : (words T).toWord = outsideLeft ++ v ++ outsideRight)
    (hStart : (signedOcc T a).1.length ≤ outsideLeft.length)
    (hEnd : outsideLeft.length + v.length ≤
      (signedOcc T b).1.length + (signedOcc T b).2.1.length)
    (hsmall : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n 2 (FreeGroup.mk v) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n 2 ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length)) :
    ∃ L u W₀ D z E W₁ w R : List (Fin m × Bool),
      RankTwoCorrectionPerimeterHypotheses m n (words T) v L u W₀ D z E W₁ w R
        (fun B => ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
          H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
          triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧
          (B <:+: d₁.toWord ∨ B <:+: d₂.toWord ∨ B <:+: d₃.toWord)) := by
  classical
  let before := (Finset.Icc a b).filter (fun k => (signedOcc T k).1.length ≤ outsideLeft.length)
  have ha : a ∈ before := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, hStart⟩
  have hNonempty : before.Nonempty := ⟨a, ha⟩
  let i := before.max' hNonempty
  have hi := Finset.mem_filter.mp (Finset.max'_mem before hNonempty)
  have hai : a ≤ i := (Finset.mem_Icc.mp hi.1).1
  have hib : i ≤ b := (Finset.mem_Icc.mp hi.1).2
  have hiStart : (signedOcc T i).1.length ≤ outsideLeft.length := hi.2
  by_cases hiLast : i = b
  · have hBWord := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp (hRun.signed.side T b).maximal).2.1
    have hV : v <:+: (signedOcc T b).2.1 := isInfix_of_literal_interval_containment
      (words T).toWord outsideLeft v outsideRight
      (signedOcc T b).1 (signedOcc T b).2.1 (signedOcc T b).2.2 hWord hBWord
      (by simpa only [hiLast] using hiStart) hEnd
    obtain ⟨K, hPeriod⟩ := (hRun.signed.side T b).fractional
    have hone := one_mem_canonicalWords_of_core (hprev 1 le_rfl).toRankCoreHypotheses
    generalize hSelected : triangles 1 (1 : FreeGroup (Fin m)) 1 = tuple
    obtain ⟨p, q, X, d₁, d₂, d₃⟩ := tuple
    refine ⟨(signedOcc T b).1, (signedOcc T b).2.1, [], [], [], [], [], [], (signedOcc T b).2.2, ?_⟩
    refine ⟨by simpa only [List.append_nil, List.nil_append] using hBWord,
      by simpa only [List.append_nil, List.nil_append] using hV, ?_, ?_⟩
    · intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl
      · exact ⟨signedRoots T b, K, (hRun.signed.side T b).relator, hPeriod.isInfix⟩
      · exact ⟨signedRoots T b, 0, (hRun.signed.side T b).relator, List.nil_infix⟩
      · exact ⟨signedRoots T b, 0, (hRun.signed.side T b).relator, List.nil_infix⟩
    · intro B hB
      have hNil : B = [] := by simpa only [List.mem_cons, List.not_mem_nil, or_false,
          or_self] using hB
      rw [hNil]
      exact ⟨1, 1, p, q, X, d₁, d₂, d₃, hone, hone, hSelected, Or.inl List.nil_infix⟩
  · have hibLt : i < b := lt_of_le_of_ne hib hiLast
    let j : Fin N := ⟨i.val + 1, by have := b.isLt; change i.val < b.val at hibLt; omega⟩
    have hCover : i ⋖ j := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
    have hjb : j ≤ b := by change i.val + 1 ≤ b.val; change i.val < b.val at hibLt; omega
    have hjStart : outsideLeft.length < (signedOcc T j).1.length := by
      by_contra hNot
      have hjBefore : j ∈ before := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hai.trans hCover.lt.le, hjb⟩, le_of_not_gt hNot⟩
      exact (not_le_of_gt hCover.lt) (Finset.le_max' before j hjBefore)
    have hjEnd : outsideLeft.length + v.length ≤
        (signedOcc T j).1.length + (signedOcc T j).2.1.length := by
      by_contra hNot
      have hEndLt : (signedOcc T j).1.length + (signedOcc T j).2.1.length <
          outsideLeft.length + v.length := lt_of_not_ge hNot
      have hjNe : j ≠ b := by intro h; rw [h] at hEndLt; omega
      have haj : a < j := lt_of_le_of_lt hai hCover.lt
      have hLargeJ := hLarge j haj (lt_of_le_of_ne hjb hjNe)
      obtain ⟨K, hPeriod⟩ := (hRun.signed.side T j).fractional
      exact no_strict_internal_large_rank_two_mark hm hn hbound
        (fun k hk => (hprev k hk).toRankCoreHypotheses) (words T) (signedRoots T j)
        outsideLeft v outsideRight (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
        hWord (hRun.signed.side T j).maximal (hRun.signed.side T j).relator K hPeriod hLargeJ hsmall
        ⟨hjStart, hEndLt⟩
    exact exists_rank_two_perimeter_between_essential_adjacent_sides
      (hRun := hRun) (hm := hm) (hn := hn) (hbound := hbound) (hprev := hprev)
      (hSmall := hSmall) (i := i) (j := j) (hCover := hCover)
      (hEssential := hChain i j hCover hai hjb) (T := T)
      (outsideLeft := outsideLeft) (v := v) (outsideRight := outsideRight)
      (hWord := hWord) (hStart := hiStart) (hEnd := hjEnd)

include hRun in
private theorem exists_rank_two_last_side_periodic_prefix_and_correction_tail
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (j : Fin N) (hLast : ∀ i : Fin N, i ≤ j) (T : Finset (Fin N))
    (G w : List (Fin m × Bool)) (hRight : (signedOcc ∅ j).2.2 = G ++ w)
    (hConstant : ∃ c : Fin m × Bool, G = List.replicate G.length c)
    (a : FreeGroup (Fin m)) (K : ℕ)
    (hw : w <:+: (List.replicate K a.toWord).flatten) :
    ∃ u C₁ C₂ w' : List (Fin m × Bool),
      (words T).toWord = (signedOcc T j).1 ++ u ++ C₁ ++ C₂ ++ w' ∧
      u <+: (signedOcc T j).2.1 ∧ 16 * lengths j ≤ u.length ∧
      w' <:+: (List.replicate K a.toWord).flatten ∧
      ∀ C ∈ [C₁, C₂], ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
        H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
        triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧
        (C <:+: d₁.toWord ∨ C <:+: d₂.toWord ∨ C <:+: d₃.toWord) := by
  classical
  have hCore : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  obtain ⟨letter, hG⟩ := hConstant
  have hGSource : G <:+: (words ∅).toWord := by
    have hWord := ((isMaximalRankOccurrence_iff n 2 (words ∅) _ _ _).mp
      (hRun.signed.side ∅ j).maximal).2.1
    exact ⟨(signedOcc ∅ j).1 ++ (signedOcc ∅ j).2.1, w,
      by simpa only [hRight, List.append_assoc] using hWord.symm⟩
  have hCap (C : List (Fin m × Bool)) (hC : C <:+: G) :
      ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
        H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
        triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧ C <:+: d₃.toWord := by
    have hCConstant : C = List.replicate C.length letter := by
      rw [hG] at hC
      exact eq_replicate_of_infix_constant_run hC
    have hBalanced : C.length ≤ n / 2 := (canonicalWords_one_iff n hn (words ∅)).mp
      (hRun.family.stage ∅).canonical letter.1 letter.2 C.length
        (by change List.replicate C.length letter <:+: (words ∅).toWord
            rw [← hCConstant]
            exact hC.trans hGSource)
    exact exists_selected_rank_one_outgoing_containing_constant_word hn (hCore 1 le_rfl)
      C letter C.length hCConstant hBalanced
  by_cases hj : j ∈ T
  · let U := T.erase j
    have hjU : j ∉ U := Finset.notMem_erase j T
    have hLeft : ∀ i ∈ U, i < j := by
      intro i hi
      exact lt_of_le_of_ne (hLast i) (Finset.mem_erase.mp hi).1
    have hUnprocessed := (hRun.signed.side U j).unprocessed hjU
    have hFamilyRight : (familyOcc U j).2.2 = G ++ w := by
      have hContext := (hRun.signed.right_context_and_cap_eq_empty_of_left_mask j U hLeft).1
      simpa only [hUnprocessed.1] using hContext.trans hRight
    have hActive : j ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjU⟩
    obtain ⟨J, hPeriod⟩ := (hRun.family.stage U).fractional j hActive
    obtain ⟨p₀, d₀₁, d₀₂, d₀₃, e₀, middle₀, tail₀, hDiagram₀⟩ :=
      hRun.signed.processed_diagram T j hj
    have hNormal := (hRun.family.face U j hActive).2.1
    rw [show insert j U = T from Finset.insert_erase hj] at hNormal
    have hPeriodLength := (hRun.family.stage U).period_length j hActive
    obtain ⟨P, Q, d₁, d₂, d₃, e₁, e₂, e₃, middle, hSourceRight, hDiagram, hMiddleLong,
        _hLeftSelected, hRightSelected⟩ := exists_actual_selected_rank_two_face_diagram
      hm hn hbound hprev (words U) (words T) (familyRoots U j)
      (familyOcc U j).1 (familyOcc U j).2.1 (familyOcc U j).2.2
      (hRun.family.stage U).canonical ((hRun.family.stage U).relator j hActive)
      ((hRun.family.stage U).maximal j hActive) J hPeriod
      ((hRun.family.stage U).sixteen_periods hActive)
      ((hRun.family.stage U).upper_le_n_sub_fortysix hActive) hNormal
      (signedOcc T j) (signedRoots T j)
      ⟨p₀, d₀₁, d₀₂, d₀₃, e₀, middle₀, tail₀,
        by simpa only [U, hPeriodLength] using hDiagram₀⟩
    have hQSuffix : Q.toWord <:+ G ++ w :=
      ⟨e₂.toWord, hSourceRight.symm.trans hFamilyRight⟩
    have hRemainder : ∃ C₂ w' : List (Fin m × Bool),
        Q.toWord = C₂ ++ w' ∧ C₂ <:+: G ∧ w' <:+ w := by
      by_cases hShort : Q.toWord.length ≤ w.length
      · exact ⟨[], Q.toWord, by rw [List.nil_append], List.nil_infix,
          List.suffix_of_suffix_length_le hQSuffix (List.suffix_append G w) hShort⟩
      · obtain ⟨C₂, hC₂⟩ := List.suffix_of_suffix_length_le (List.suffix_append G w)
          hQSuffix (by omega)
        have hGLeft : e₂.toWord ++ C₂ = G := by
          apply List.append_cancel_right (bs := w)
          simpa only [← hC₂, List.append_assoc] using hSourceRight.symm.trans hFamilyRight
        exact ⟨C₂, w, hC₂.symm, (show C₂ <:+ G from ⟨e₂.toWord, hGLeft⟩).isInfix,
          List.suffix_refl _⟩
    obtain ⟨C₂, w', hQ, hC₂, hw'⟩ := hRemainder
    have hObserverWord := ((isMaximalRankOccurrence_iff n 2 (words T) _ _ _).mp
      (hRun.signed.side T j).maximal).2.1
    have hOwnerPrefix : (signedOcc T j).1 <+: (words T).toWord :=
      ⟨(signedOcc T j).2.1 ++ (signedOcc T j).2.2,
        by simpa only [List.append_assoc] using hObserverWord.symm⟩
    have hMiddlePrefix : P.toWord ++ d₃.toWord ++ middle <+: (words T).toWord :=
      ⟨e₃.toWord ++ Q.toWord, by simpa only [List.append_assoc] using hDiagram.word.symm⟩
    obtain ⟨u, hu⟩ := List.prefix_of_prefix_length_le hOwnerPrefix hMiddlePrefix (by
      have hStart := hDiagram.contains_start
      simp only [List.length_append]
      omega)
    have hBodyPrefix : u <+: (signedOcc T j).2.1 := by
      obtain ⟨rest, hRest⟩ := List.prefix_of_prefix_length_le hMiddlePrefix
        (show (signedOcc T j).1 ++ (signedOcc T j).2.1 <+: (words T).toWord from
          ⟨(signedOcc T j).2.2, by simpa only [List.append_assoc] using hObserverWord.symm⟩) (by
            have hEnd := hDiagram.contains_end
            simpa only [List.length_append] using hEnd)
      refine ⟨rest, ?_⟩
      apply List.append_cancel_left (as := (signedOcc T j).1)
      simpa only [← hu, List.append_assoc] using hRest
    have huLong : 16 * lengths j ≤ u.length := by
      have huLen := congrArg List.length hu
      have hStart := hDiagram.contains_start
      simp only [List.length_append] at huLen
      rw [hPeriodLength] at hMiddleLong
      omega
    refine ⟨u, e₃.toWord, C₂, w', ?_, hBodyPrefix, huLong, hw'.isInfix.trans hw, ?_⟩
    · simpa only [hQ, ← hu, List.append_assoc] using hDiagram.word
    · intro C hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · obtain ⟨H, K, p, q, X, hH, hK, hSelected⟩ := hRightSelected
        exact ⟨H, K, p, q, X, e₁, e₂, e₃, hH, hK, hSelected, Or.inr (Or.inr (List.infix_refl _))⟩
      · obtain ⟨H, K, p, q, X, f₁, f₂, f₃, hH, hK, hSelected, hSub⟩ := hCap _ hC₂
        exact ⟨H, K, p, q, X, f₁, f₂, f₃, hH, hK, hSelected, Or.inr (Or.inr hSub)⟩
  · have hLeft : ∀ i ∈ T, i < j := by
      intro i hi
      exact lt_of_le_of_ne (hLast i) (fun hij => hj (hij ▸ hi))
    have hCurrentRight := (hRun.signed.right_context_and_cap_eq_empty_of_left_mask j T
        hLeft).1.trans hRight
    have hWord := ((isMaximalRankOccurrence_iff n 2 (words T) _ _ _).mp
      (hRun.signed.side T j).maximal).2.1
    obtain ⟨H, K, p, q, X, d₁, d₂, d₃, hH, hK, hSelected, hSub⟩ := hCap G (List.infix_refl _)
    refine ⟨(signedOcc T j).2.1, [], G, w, ?_, List.prefix_refl _,
      (hRun.signed.side T j).lower, hw, ?_⟩
    · simpa only [hCurrentRight, List.nil_append, List.append_assoc] using hWord
    · intro C hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      refine ⟨H, K, p, q, X, d₁, d₂, d₃, hH, hK, hSelected, Or.inr (Or.inr ?_)⟩
      rcases hC with rfl | rfl
      · exact List.nil_infix
      · exact hSub

include hRun in
private theorem exists_rank_two_selected_gap_before_essential_adjacent_side
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) A)
    (i j : Fin N) (hCover : i ⋖ j) (hEssential : interacts i j) (T : Finset (Fin N)) :
    ∃ u G : List (Fin m × Bool),
      (signedOcc T j).1 = (signedOcc T i).1 ++ u ++ G ∧ u <+: (signedOcc T i).2.1 ∧
      ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
        H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
        triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧ G <:+: d₃.toWord := by
  classical
  have hIWord := ((isMaximalRankOccurrence_iff n 2 (words T) _ _ _).mp
    (hRun.signed.side T i).maximal).2.1
  have hJWord := ((isMaximalRankOccurrence_iff n 2 (words T) _ _ _).mp
    (hRun.signed.side T j).maximal).2.1
  have hIPrefix : (signedOcc T i).1 ++ (signedOcc T i).2.1 <+: (words T).toWord :=
    ⟨(signedOcc T i).2.2, by simpa only [List.append_assoc] using hIWord.symm⟩
  have hJPrefix : (signedOcc T j).1 <+: (words T).toWord :=
    ⟨(signedOcc T j).2.1 ++ (signedOcc T j).2.2,
      by simpa only [List.append_assoc] using hJWord.symm⟩
  by_cases hDisjoint : (signedOcc T i).1.length + (signedOcc T i).2.1.length ≤
      (signedOcc T j).1.length
  · obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le hIPrefix hJPrefix
      (by simpa only [List.length_append] using hDisjoint)
    have hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G := hG.symm
    exact ⟨(signedOcc T i).2.1, G, hGap, List.prefix_refl _,
      exists_selected_rank_one_cap_for_essential_rank_two_gap
        hRun.toRankWinnerComparisonDataHypotheses hbound hSmall hm hn hprev
        i j hCover hEssential T G hGap⟩
  · have hLeftPrefix : (signedOcc T i).1 <+: (words T).toWord :=
      ⟨(signedOcc T i).2.1 ++ (signedOcc T i).2.2,
        by simpa only [List.append_assoc] using hIWord.symm⟩
    obtain ⟨u, hu⟩ := List.prefix_of_prefix_length_le hLeftPrefix hJPrefix
      (hRun.signed.ordered T hCover.lt).le
    obtain ⟨rest, hRest⟩ := List.prefix_of_prefix_length_le hJPrefix hIPrefix
      (by simp only [List.length_append]; omega)
    have hU : u <+: (signedOcc T i).2.1 := by
      refine ⟨rest, ?_⟩
      apply List.append_cancel_left (as := (signedOcc T i).1)
      simpa only [← hu, List.append_assoc] using hRest
    have hone := one_mem_canonicalWords_of_core (hprev 1 le_rfl).toRankCoreHypotheses
    generalize hSelected : triangles 1 (1 : FreeGroup (Fin m)) 1 = tuple
    obtain ⟨p, q, X, d₁, d₂, d₃⟩ := tuple
    exact ⟨u, [], by simpa only [List.append_nil] using hu.symm, hU,
      1, 1, p, q, X, d₁, d₂, d₃, hone, hone, hSelected, List.nil_infix⟩

include hRun in
private theorem exists_rank_two_perimeter_from_essential_chain_and_actual_tail
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) A)
    (a b : Fin N) (hab : a ≤ b) (T : Finset (Fin N))
    (hChain : ∀ i j : Fin N, i ⋖ j → a ≤ i → j ≤ b → interacts i j)
    (hLarge : ∀ k : Fin N, a < k → k < b →
      78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length)
    (uB C₁ C₂ w : List (Fin m × Bool))
    (hTailWord : (words T).toWord = (signedOcc T b).1 ++ uB ++ C₁ ++ C₂ ++ w)
    (hBPrefix : uB <+: (signedOcc T b).2.1) (hBLong : 16 * lengths b ≤ uB.length)
    (period : FreeGroup (Fin m)) (J : ℕ) (hPeriod : period ^ n ∈ relators n 2)
    (hw : w <:+: (List.replicate J period.toWord).flatten)
    (hCaps : ∀ C ∈ [C₁, C₂], ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
      H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
      triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧
      (C <:+: d₁.toWord ∨ C <:+: d₂.toWord ∨ C <:+: d₃.toWord))
    (outsideLeft v outsideRight : List (Fin m × Bool))
    (hWord : (words T).toWord = outsideLeft ++ v ++ outsideRight)
    (hStart : (signedOcc T a).1.length ≤ outsideLeft.length)
    (hsmall : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n 2 (FreeGroup.mk v) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n 2 ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length)) :
    ∃ L u W₀ D z E W₁ w R : List (Fin m × Bool),
      RankTwoCorrectionPerimeterHypotheses m n (words T) v L u W₀ D z E W₁ w R
        (fun B => ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
          H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
          triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧
          (B <:+: d₁.toWord ∨ B <:+: d₂.toWord ∨ B <:+: d₃.toWord)) := by
  classical
  by_cases hEnd : outsideLeft.length + v.length ≤ (signedOcc T b).1.length + uB.length
  · exact exists_rank_two_perimeter_inside_essential_chain
      (hRun := hRun) (hm := hm) (hn := hn) (hbound := hbound) (hprev := hprev)
      (hSmall := hSmall) (a := a) (b := b) (hab := hab) (T := T)
      (hChain := hChain) (hLarge := hLarge) (outsideLeft := outsideLeft) (v := v)
      (outsideRight := outsideRight) (hWord := hWord) (hStart := hStart)
      (hEnd := by have hLength := hBPrefix.length_le; omega) (hsmall := hsmall)
  have hEndLt : (signedOcc T b).1.length + uB.length < outsideLeft.length + v.length :=
    lt_of_not_ge hEnd
  let before := (Finset.Icc a b).filter (fun k => (signedOcc T k).1.length ≤ outsideLeft.length)
  have ha : a ∈ before := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, hStart⟩
  have hNonempty : before.Nonempty := ⟨a, ha⟩
  let i := before.max' hNonempty
  have hi := Finset.mem_filter.mp (Finset.max'_mem before hNonempty)
  have hai : a ≤ i := (Finset.mem_Icc.mp hi.1).1
  have hib : i ≤ b := (Finset.mem_Icc.mp hi.1).2
  have hiStart : (signedOcc T i).1.length ≤ outsideLeft.length := hi.2
  have hData : ∃ u G : List (Fin m × Bool),
      (signedOcc T b).1 = (signedOcc T i).1 ++ u ++ G ∧
      (u = [] ∨ u <+: (signedOcc T i).2.1) ∧
      ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m), H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
        triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧ G <:+: d₃.toWord := by
    by_cases hiLast : i = b
    · have hone := one_mem_canonicalWords_of_core (hprev 1 le_rfl).toRankCoreHypotheses
      generalize hSelected : triangles 1 (1 : FreeGroup (Fin m)) 1 = tuple
      obtain ⟨p, q, X, d₁, d₂, d₃⟩ := tuple
      exact ⟨[], [], by simp only [hiLast, List.append_nil], Or.inl rfl,
        1, 1, p, q, X, d₁, d₂, d₃, hone, hone, hSelected, List.nil_infix⟩
    · have hibLt : i < b := lt_of_le_of_ne hib hiLast
      let j : Fin N := ⟨i.val + 1, by have := b.isLt; change i.val < b.val at hibLt; omega⟩
      have hCover : i ⋖ j := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
      have hjb : j ≤ b := by change i.val + 1 ≤ b.val; change i.val < b.val at hibLt; omega
      have hjStart : outsideLeft.length < (signedOcc T j).1.length := by
        by_contra hNot
        have hjBefore : j ∈ before := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hai.trans hCover.lt.le, hjb⟩, le_of_not_gt hNot⟩
        exact (not_le_of_gt hCover.lt) (Finset.le_max' before j hjBefore)
      have hjLast : j = b := by
        by_contra hjNot
        have hjLt : j < b := lt_of_le_of_ne hjb hjNot
        obtain ⟨I, hI⟩ := (hRun.signed.side T j).fractional
        obtain ⟨K, hK⟩ := (hRun.signed.side T b).fractional
        have hJBEnd := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hRun.signed.side T
            j).maximal).end_le_start_add_sixteen
          m n hm hn hbound 2 (by omega) (fun k hk => (hprev k hk).toRankCoreHypotheses)
          (words T) (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
          (signedOcc T b).1 (signedOcc T b).2.1 (signedOcc T b).2.2
          (hRun.signed.side T b).maximal (signedRoots T j) (signedRoots T b)
          (hRun.signed.side T j).relator (hRun.signed.side T b).relator
          I K hI hK (hRun.signed.ordered T hjLt)
        rw [(hRun.signed.side T b).period_length] at hJBEnd
        have hEndJ : (signedOcc T j).1.length + (signedOcc T j).2.1.length <
            outsideLeft.length + v.length := lt_of_le_of_lt
          (hJBEnd.2.trans (Nat.add_le_add_left hBLong _)) hEndLt
        exact no_strict_internal_large_rank_two_mark hm hn hbound
          (fun k hk => (hprev k hk).toRankCoreHypotheses) (words T) (signedRoots T j)
          outsideLeft v outsideRight (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
          hWord (hRun.signed.side T j).maximal (hRun.signed.side T j).relator I hI
          (hLarge j (lt_of_le_of_lt hai hCover.lt) hjLt) hsmall ⟨hjStart, hEndJ⟩
      have hCoverB : i ⋖ b := by simpa only [hjLast] using hCover
      obtain ⟨u, G, hGap, hU, hSelected⟩ :=
          exists_rank_two_selected_gap_before_essential_adjacent_side
        (hRun := hRun) (hm := hm) (hn := hn) (hbound := hbound) (hprev := hprev)
        (hSmall := hSmall) (i := i) (j := b) (hCover := hCoverB)
        (hEssential := hChain i b hCoverB hai le_rfl) (T := T)
      exact ⟨u, G, hGap, Or.inr hU, hSelected⟩
  obtain ⟨u, G, hGap, hU, H, K, p, q, X, d₁, d₂, d₃, hH, hK, hSelected, hG⟩ := hData
  have hSpanWord : (words T).toWord =
      (signedOcc T i).1 ++ (u ++ G ++ uB ++ C₁ ++ C₂ ++ w) ++ [] := by
    simpa only [hGap, List.append_nil, List.append_assoc] using hTailWord
  have hV : v <:+: u ++ G ++ uB ++ C₁ ++ C₂ ++ w :=
    isInfix_of_literal_interval_containment (words T).toWord outsideLeft v outsideRight
      (signedOcc T i).1 (u ++ G ++ uB ++ C₁ ++ C₂ ++ w) []
      hWord hSpanWord hiStart (by
        have hLen := congrArg List.length (hWord.symm.trans hSpanWord)
        simp only [List.length_append, List.length_nil] at hLen ⊢
        omega)
  obtain ⟨I, hI⟩ := (hRun.signed.side T i).fractional
  obtain ⟨B, hB⟩ := (hRun.signed.side T b).fractional
  refine ⟨(signedOcc T i).1, u, G, [], uB, C₁, C₂, w, [], ?_⟩
  refine ⟨by simpa only [List.nil_append, List.append_assoc] using hSpanWord,
    by simpa only [List.nil_append, List.append_assoc] using hV, ?_, ?_⟩
  · intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · refine ⟨signedRoots T i, I, (hRun.signed.side T i).relator, ?_⟩
      rcases hU with rfl | hU
      · exact List.nil_infix
      · exact hU.isInfix.trans hI.isInfix
    · exact ⟨signedRoots T b, B, (hRun.signed.side T b).relator, hBPrefix.isInfix.trans hB.isInfix⟩
    · exact ⟨period, J, hPeriod, hw⟩
  · intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · exact ⟨H, K, p, q, X, d₁, d₂, d₃, hH, hK, hSelected, Or.inr (Or.inr hG)⟩
    · exact ⟨H, K, p, q, X, d₁, d₂, d₃, hH, hK, hSelected, Or.inl List.nil_infix⟩
    · exact hCaps _ (by simp)
    · exact hCaps _ (by simp)

include hRun in
private theorem exists_rank_two_first_selected_prefix_cut
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (T : Finset (Fin N)) (i : Fin N) (hi : i ∈ T) (hFirst : ∀ k ∈ T, i ≤ k) :
    ∃ P : FreeGroup (Fin m), P.toWord <+: A.toWord ∧ P.toWord <+: (words T).toWord ∧
      (P.toWord.length < (signedOcc T i).1.length →
        ∃ F : List (Fin m × Bool), (signedOcc T i).1 = P.toWord ++ F ∧
          ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
            H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
            triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧ F <:+: d₃.toWord) := by
  classical
  obtain ⟨P, Q, hChosen, hProtected, _hProtectedRight, _hPshort, _hQshort,
      d₁, d₂, d₃, e, middle, tail, capLeft, _hDiagram, hCapLeft, _hCapShort, hSelected⟩ :=
    exists_rank_selected_singleton_boundaries_with_selected_marked_caps hm hn hbound (by omega : 2
        ≤ 2)
      hprev hRun.family hRun.signed i
  have hPSource : P.toWord <+: A.toWord := by
    obtain ⟨f₁, f₂, f₃, e₁, e₂, e₃, middle, _, _, _, hLeft, _⟩ := hChosen.diagram
    have hSource := ((isMaximalRankOccurrence_iff n 2 (words ∅) _ _ _).mp
      ((hRun.family.stage ∅).maximal i (by simp))).2.1
    rw [hRun.family.source] at hSource
    exact ⟨f₁.toWord ++ (familyOcc ∅ i).2.1 ++ (familyOcc ∅ i).2.2,
      by simpa only [hLeft, List.append_assoc] using hSource.symm⟩
  have hPOutput := hRun.signed.prefix_of_first_processed_cut i T hi hFirst P.toWord hProtected
  have hLeft := hRun.signed.left_context_eq_singleton_of_first_processed i T hi hFirst
  refine ⟨P, hPSource, hPOutput, ?_⟩
  intro hStart
  have hOwnerPrefix : (signedOcc T i).1 <+: (words T).toWord :=
    ⟨(signedOcc T i).2.1 ++ (signedOcc T i).2.2,
      by simpa only [List.append_assoc] using
        (((isMaximalRankOccurrence_iff n 2 (words T) _ _ _).mp
          (hRun.signed.side T i).maximal).2.1).symm⟩
  obtain ⟨F, hF⟩ := List.prefix_of_prefix_length_le hPOutput hOwnerPrefix hStart.le
  have hFCap : F <+: d₃.toWord := by
    refine ⟨capLeft, ?_⟩
    apply List.append_cancel_left (as := P.toWord)
    simpa only [← hLeft, ← hF, List.append_assoc] using hCapLeft.symm
  obtain ⟨H, K, p, q, X, hH, hK, hTuple⟩ := hSelected
  exact ⟨F, hF.symm, H, K, p, q, X, d₁, d₂, d₃, hH, hK, hTuple, hFCap.isInfix⟩

include hRun in
private theorem exists_rank_two_prefix_perimeter_of_actual_final_chain
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) A)
    (T : Finset (Fin N)) (i b : Fin N) (hi : i ∈ T) (hFirst : ∀ k ∈ T, i ≤ k)
    (hib : i ≤ b) (hLast : ∀ k : Fin N, k ≤ b)
    (hChain : ∀ j k : Fin N, j ⋖ k → i ≤ j → k ≤ b → interacts j k)
    (hLarge : ∀ k : Fin N, i < k → k < b →
      78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length)
    (G w : List (Fin m × Bool)) (hRight : (signedOcc ∅ b).2.2 = G ++ w)
    (hConstant : ∃ c : Fin m × Bool, G = List.replicate G.length c)
    (period : FreeGroup (Fin m)) (J : ℕ) (hPeriod : period ^ n ∈ relators n 2)
    (hw : w <:+: (List.replicate J period.toWord).flatten)
    (outsideLeft v outsideRight : List (Fin m × Bool))
    (hWord : (words T).toWord = outsideLeft ++ v ++ outsideRight)
    (hBefore : ∀ P : List (Fin m × Bool), P <+: A.toWord → P <+: (words T).toWord →
      P.length ≤ outsideLeft.length)
    (hsmall : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n 2 (FreeGroup.mk v) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n 2 ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length)) :
    ∃ L u W₀ D z E W₁ w R : List (Fin m × Bool),
      RankTwoCorrectionPerimeterHypotheses m n (words T) v L u W₀ D z E W₁ w R
        (fun B => ∃ H K p q X d₁ d₂ d₃ : FreeGroup (Fin m),
          H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
          triangles 1 H K = (p, q, X, d₁, d₂, d₃) ∧
          (B <:+: d₁.toWord ∨ B <:+: d₂.toWord ∨ B <:+: d₃.toWord)) := by
  classical
  by_cases hStart : (signedOcc T i).1.length ≤ outsideLeft.length
  · obtain ⟨uB, C₁, C₂, w', hTailWord, hBPrefix, hBLong, hw', hCaps⟩ :=
      exists_rank_two_last_side_periodic_prefix_and_correction_tail
        (hRun := hRun) (hm := hm) (hn := hn) (hbound := hbound) (hprev := hprev)
        (j := b) (hLast := hLast) (T := T) (G := G) (w := w) (hRight := hRight)
        (hConstant := hConstant) (a := period) (K := J) (hw := hw)
    exact exists_rank_two_perimeter_from_essential_chain_and_actual_tail
      (hRun := hRun) (hm := hm) (hn := hn) (hbound := hbound) (hprev := hprev)
      (hSmall := hSmall) (a := i) (b := b) (hab := hib) (T := T)
      (hChain := hChain) (hLarge := hLarge) (uB := uB) (C₁ := C₁) (C₂ := C₂) (w := w')
      (hTailWord := hTailWord) (hBPrefix := hBPrefix) (hBLong := hBLong)
      (period := period) (J := J) (hPeriod := hPeriod) (hw := hw') (hCaps := hCaps)
      (outsideLeft := outsideLeft) (v := v) (outsideRight := outsideRight)
      (hWord := hWord) (hStart := hStart) (hsmall := hsmall)
  · have hStartLt : outsideLeft.length < (signedOcc T i).1.length := lt_of_not_ge hStart
    obtain ⟨P, hPSource, hPOutput, hCut⟩ := exists_rank_two_first_selected_prefix_cut
      (hRun := hRun) (hm := hm) (hn := hn) (hbound := hbound) (hprev := hprev)
      (T := T) (i := i) (hi := hi) (hFirst := hFirst)
    have hPBefore := hBefore P.toWord hPSource hPOutput
    obtain ⟨F, hFirstLeft, H, K, p, q, X, d₁, d₂, d₃, hH, hK, hSelected, hCap⟩ := hCut
      (lt_of_le_of_lt hPBefore hStartLt)
    have hFirstWord := ((isMaximalRankOccurrence_iff n 2 (words T) _ _ _).mp
      (hRun.signed.side T i).maximal).2.1
    have hEnd : outsideLeft.length + v.length ≤
        (signedOcc T i).1.length + (signedOcc T i).2.1.length := by
      by_contra hNot
      obtain ⟨I, hI⟩ := (hRun.signed.side T i).fractional
      have hLong := (prepared_rank_two_mark_lengths
        hRun.toRankWinnerComparisonDataHypotheses hbound hSmall T i hi).2 hFirst
      exact no_strict_internal_large_rank_two_mark hm hn hbound
        (fun k hk => (hprev k hk).toRankCoreHypotheses) (words T) (signedRoots T i)
        outsideLeft v outsideRight (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2
        hWord (hRun.signed.side T i).maximal (hRun.signed.side T i).relator I hI
        hLong.le hsmall ⟨hStartLt, lt_of_not_ge hNot⟩
    have hSpanWord : (words T).toWord = P.toWord ++ (F ++ (signedOcc T i).2.1) ++
        (signedOcc T i).2.2 := by
      simpa only [hFirstLeft, List.append_assoc] using hFirstWord
    have hV : v <:+: F ++ (signedOcc T i).2.1 := isInfix_of_literal_interval_containment
      (words T).toWord outsideLeft v outsideRight P.toWord (F ++ (signedOcc T i).2.1)
      (signedOcc T i).2.2 hWord hSpanWord hPBefore (by
        have hFirstLength := congrArg List.length hFirstLeft
        simp only [List.length_append] at hFirstLength ⊢
        omega)
    obtain ⟨I, hI⟩ := (hRun.signed.side T i).fractional
    refine ⟨P.toWord, [], F, [], (signedOcc T i).2.1, [], [], [], (signedOcc T i).2.2, ?_⟩
    refine ⟨by simpa only [List.nil_append, List.append_nil, List.append_assoc] using hSpanWord,
      by simpa only [List.nil_append, List.append_nil] using hV, ?_, ?_⟩
    · intro C hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · exact ⟨signedRoots T i, 0, (hRun.signed.side T i).relator, List.nil_infix⟩
      · exact ⟨signedRoots T i, I, (hRun.signed.side T i).relator, hI.isInfix⟩
      · exact ⟨signedRoots T i, 0, (hRun.signed.side T i).relator, List.nil_infix⟩
    · intro C hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      refine ⟨H, K, p, q, X, d₁, d₂, d₃, hH, hK, hSelected, Or.inr (Or.inr ?_)⟩
      rcases hC with rfl | rfl | rfl | rfl
      · exact hCap
      · exact List.nil_infix
      · exact List.nil_infix
      · exact List.nil_infix

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hPrefix : A.toWord <+: B.toWord)
    (hOtherFalse : ∀ j : Fin M, otherChoice j.val = false)
    (hTrue : ∃ i : Fin N, choice i.val = true)

namespace exists_rank_two_changed_prefix_final_chain_and_periodic_tail

private abbrev PeriodicTailChain
    (K : ℕ)
    (words : Finset (Fin (K + 1)) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool) × List (Fin m ×
      Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin (K + 1)) → Fin (K + 1) → FreeGroup (Fin m))
    (signedOcc : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool) × List (Fin m ×
      Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin (K + 1)) → Fin (K + 1) → FreeGroup (Fin m))
    (cost : Fin (K + 1) → Bool → Bool → Bool → ℚ)
    (interacts : Fin (K + 1) → Fin (K + 1) → Prop) : Prop :=
    let last : Fin (K + 1) := Fin.last K
    ∀ (_ : ∀ (i : Fin (K + 1)), i ≤ last),
    ∀ (_ : ∀ k ≤ 1, RankCoreHypotheses m n k triangles),
    ∀ (hKM : K + 1 ≤ M),
    ∀ (_ : ∀ (q : Fin K),
      (otherFamilyOcc ∅ (Fin.castLE hKM q.castSucc)).1 = (familyOcc ∅ q.castSucc).1 ∧
        (otherFamilyOcc ∅ (Fin.castLE hKM q.castSucc)).2.1 = (familyOcc ∅ q.castSucc).2.1 ∧
          otherFamilyRoots ∅ (Fin.castLE hKM q.castSucc) = familyRoots ∅ q.castSucc),
    ∀ (_ : ∀ (q : Fin K) (l own right : Bool),
      otherCost (Fin.castLE hKM q.castSucc) l own right = cost (Fin.castLE (le_refl (K + 1))
      q.castSucc) l own right),
    ∀ (_ : ∀ (i : Fin (K + 1)), (↑i : ℕ) + 1 < K + 1 → ∀ (l own q : Bool), otherCost
      (Fin.castLE hKM i) l own q = cost i l own q),
    let f : Fin K → Fin (K + 1) := fun q => q.castSucc
    let g : Fin K → Fin M := fun q => Fin.castLE hKM q.castSucc
    ∀ (tailFalse : List (Fin m × Bool)),
    ∀ (otherTailFalse : List (Fin m × Bool)),
    ∀ (_ : ∀ (T : Finset (Fin K)),
      ∃ Q,
        (words (Finset.image f T)).toWord = Q ++ (List.replicate 15 (signedRoots ∅
      last).toWord).flatten ++ tailFalse ∧
          (otherWords (Finset.image g T)).toWord =
              Q ++ (List.replicate 15 (signedRoots ∅ last).toWord).flatten ++ otherTailFalse ∧
            (∀ (k : Fin K),
                (signedOcc (Finset.image f T) (f k)).1.length + (signedOcc (Finset.image f T)
      (f k)).2.1.length <
                  (Q ++ (List.replicate 15 (signedRoots ∅ last).toWord).flatten).length) ∧
              ∀ (k : Fin K),
                (signedOcc (Finset.image f T) (f k)).1 = (otherSignedOcc (Finset.image g T) (g
      k)).1 ∧
                  (signedOcc (Finset.image f T) (f k)).2.1 = (otherSignedOcc (Finset.image g
      T) (g k)).2.1 ∧
                    signedRoots (Finset.image f T) (f k) = otherSignedRoots (Finset.image g T)
      (g k)),
    ∀ (_ : ∀ (i j : Fin K),
      interacts (Fin.castLE (Nat.le_succ K) i) (Fin.castLE (Nat.le_succ K) j) ↔
        otherInteracts (Fin.castLE (LE.le.trans (Nat.le_succ K) hKM) i) (Fin.castLE
      (LE.le.trans (Nat.le_succ K) hKM) j)),
    ∀ (_ : ∃ G w period J,
      (signedOcc ∅ last).2.2 = G ++ w ∧
        (∃ c, G = List.replicate G.length c) ∧ period ^ n ∈ relators n 2 ∧ w <:+:
      (List.replicate J period.toWord).flatten),
    ∃ last : Fin (K + 1), (∀ k : Fin (K + 1), k ≤ last) ∧
      ∃ G w : List (Fin m × Bool), ∃ period : FreeGroup (Fin m), ∃ J : ℕ,
        (signedOcc ∅ last).2.2 = G ++ w ∧
        (∃ c : Fin m × Bool, G = List.replicate G.length c) ∧
        period ^ n ∈ relators n 2 ∧ w <:+: (List.replicate J period.toWord).flatten ∧
        ∀ i : Fin (K + 1), choice i.val = true →
          (∀ j k : Fin (K + 1), j ⋖ k → i ≤ j → k ≤ last → interacts j k) ∧
          ∀ k : Fin (K + 1), i < k → k < last → ∀ T : Finset (Fin (K + 1)),
            78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length

include otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hOtherRun hm
    hn hbound hprev hOtherFalse in
private theorem chain_of_periodic_tail
    (K : ℕ) (lengths : Fin (K + 1) → ℕ) (cores : Fin (K + 1) → List (Fin m × Bool))
    (coreRoots : Fin (K + 1) → FreeGroup (Fin m))
    (words : Finset (Fin (K + 1)) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool) × List (Fin m ×
      Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin (K + 1)) → Fin (K + 1) → FreeGroup (Fin m))
    (familyLeft : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool))
    (familyRight : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool))
    (sideOcc : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool) × List (Fin m × Bool)
      × List (Fin m × Bool))
    (sideRoots : Finset (Fin (K + 1)) → Fin (K + 1) → FreeGroup (Fin m))
    (signedOcc : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool) × List (Fin m ×
      Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin (K + 1)) → Fin (K + 1) → FreeGroup (Fin m))
    (signedLeft : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool))
    (signedRight : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool))
    (sideCores : Fin (K + 1) → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin (K + 1) → Bool → FreeGroup (Fin m))
    (cost : Fin (K + 1) → Bool → Bool → Bool → ℚ)
    (interacts : Fin (K + 1) → Fin (K + 1) → Prop) (allowedLeft : Fin (K + 1) → Bool → Prop)
    (allowedRight : Fin (K + 1) → Bool → Prop)
    (minimum : Fin (K + 1) → Bool → Bool × Bool)
    (corners : Fin (K + 1) → Bool → Finset (Fin (K + 1)))
    (hRun : RankWinnerRunHypotheses m n 2 (K + 1) A lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice) :
    PeriodicTailChain (m := m) (n := n) (M := M) (otherFamilyOcc := otherFamilyOcc)
      (otherFamilyRoots := otherFamilyRoots) (otherWords := otherWords) (otherSignedOcc :=
      otherSignedOcc) (otherSignedRoots := otherSignedRoots) (otherCost := otherCost)
      (otherInteracts := otherInteracts) (choice := choice) (triangles := triangles) K words
      familyOcc familyRoots signedOcc signedRoots cost interacts := by
  unfold PeriodicTailChain
  classical
  intro last hLast hCore hKM hEarlierFamily hCostBefore hRows f g tailFalse otherTailFalse
    hUnturnedCube hEdgesSmall hTail
  obtain ⟨G, w, period, J, hRight, hConstant, hPeriod, hw⟩ := hTail
  refine ⟨last, hLast, G, w, period, J, hRight, hConstant, hPeriod, hw, ?_⟩
  intro i hiTrue
  by_cases hiLast : i = last
  · subst i
    constructor
    · intro j k hCover hij hkl
      exact False.elim ((not_lt_of_ge (hkl.trans hij)) hCover.lt)
    · intro k hik hki T
      exact False.elim (lt_asymm hik hki)
  · have hiVal : i.val < K := by
      by_contra hNot
      exact hiLast (Fin.ext (by change i.val = K; have := i.isLt; omega))
    let q : Fin K := ⟨i.val, hiVal⟩
    have hqCast : q.castSucc = i := Fin.ext rfl
    have hLeft (bit : Bool) : allowedLeft i bit ↔ otherAllowedLeft (Fin.castLE hKM i) bit := by
      constructor
      · exact rank_left_allowed_of_matching_complete_prefix_at_any_label
          hOtherRun.signed hRun.tables hOtherRun.tables hm hn hbound (by omega) hCore
          hOtherRun.family rankCertificationSequence interacts otherInteracts allowedLeft
              allowedRight
          otherAllowedLeft otherAllowedRight hRun.policy hOtherRun.policy
          (Nat.le_succ K) ((Nat.le_succ K).trans hKM)
          (fun k _ l own right => hCostBefore k l own right) hEdgesSmall q bit
      · exact rank_left_allowed_of_matching_complete_prefix_at_any_label
          hRun.signed hOtherRun.tables hRun.tables hm hn hbound (by omega) hCore
          hRun.family rankCertificationSequence otherInteracts interacts otherAllowedLeft
              otherAllowedRight
          allowedLeft allowedRight hOtherRun.policy hRun.policy
          ((Nat.le_succ K).trans hKM) (Nat.le_succ K)
          (fun k _ l own right => (hCostBefore k l own right).symm)
          (fun j k => (hEdgesSmall j k).symm) q bit
    have hBase : (familyOcc ∅ i).1 = (otherFamilyOcc ∅ (Fin.castLE hKM i)).1 ∧
        (familyOcc ∅ i).2.1 = (otherFamilyOcc ∅ (Fin.castLE hKM i)).2.1 ∧
        familyRoots ∅ i = otherFamilyRoots ∅ (Fin.castLE hKM i) := by
      simpa only [hqCast] using
        And.intro (hEarlierFamily q).1.symm
          (And.intro (hEarlierFamily q).2.1.symm (hEarlierFamily q).2.2.symm)
    obtain ⟨Q, hOldWord, hNewWord, hEnds, _hData⟩ := hUnturnedCube {q}
    simp only [Finset.image_singleton, f, g, hqCast] at hOldWord hNewWord hEnds
    have hInside := hEnds q
    simp only [hqCast] at hInside
    have hDistinct : choice i.val ≠ otherChoice i.val := by
      have hFalse : otherChoice i.val = false := by
        simpa only [Fin.val_castLE] using hOtherFalse (Fin.castLE hKM i)
      rw [hiTrue, hFalse]
      intro h
      cases h
    have hEscape := exists_rank_two_essential_scan_escape_of_distinct_prefix_winner_values
      (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
      (hprev := hprev) (hKN := le_refl (K + 1)) (hKM := hKM) (hRows := hRows)
      (j := i) (hNext := by omega) (hLeft := hLeft)
      (hBase := hBase) (common := Q ++ (List.replicate 15 (signedRoots ∅ last).toWord).flatten)
      (tailOld := tailFalse) (tailNew := otherTailFalse)
      (hOldWord := by simpa only [Fin.castLE_refl, List.append_assoc] using hOldWord)
      (hNewWord := by simpa only [List.append_assoc] using hNewWord)
      (hInside := hInside) (hDistinct := hDistinct)
    rcases hEscape with
        ⟨own, ha, t, gScan, scanMask, scanW, hScan, hEssential, _hLow, hRange, _hOtherFirst,
            hLarge⟩ |
        ⟨own, ha, t, gScan, scanMask, scanW, hScan, _hEssential, _hLow, hRange, hFirst, _hLarge⟩
    · have hEnd : i.val + t = K := by have := hScan.end_bound; omega
      constructor
      · intro j k hCover hij _hkl
        exact hEssential j k hCover hij (by have := k.isLt; omega)
      · intro k hik hkl T
        let u := k.val - i.val
        have hu : 1 ≤ u := by dsimp only [u]; change i.val < k.val at hik; omega
        have hut : u < t := by
          dsimp only [u]
          change k.val < K at hkl
          change i.val < k.val at hik
          omega
        have hIndex : (⟨i.val + u, by have := hScan.end_bound; omega⟩ : Fin (K + 1)) = k :=
          Fin.ext (by dsimp only [u]; change i.val < k.val at hik; omega)
        simpa only [hIndex] using hLarge u hu hut T
    · have hIrrelevant (j k : Fin (K + 1)) (hCover : j ⋖ k) (hNot : ¬interacts j k)
          (l own right : Bool) : cost j l own right = cost j l own false := by
        apply (rank_winner_certified_irrelevant_rows hRun.signed hRun.tables hRun.policy).2 j
        intro next hNext
        have hEq : next = k := hNext.unique_right hCover
        simpa only [hEq] using hNot
      have hChain := rank_prefix_essential_edges_of_actual_ambient_scan
        (hOtherTables := hOtherRun.tables) (cost := cost) (hNM := hKM) (anchor := i)
        (hScan := hScan) (hRange := hRange) (hRows := fun k hk l own right => (hRows k hk l own
            right).symm)
        (interacts := interacts) (hIrrelevant := hIrrelevant) (hFirst := hFirst)
      refine ⟨fun j k hCover hij _hkl => hChain j k hCover hij, ?_⟩
      intro k hik hkl T
      obtain ⟨l, right, hRow⟩ := hRun.tables.exists_row_at_corner T k
      have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
      have hHigh := rank_prefix_rows_ge_seventyeight_of_actual_ambient_scan
        (hOtherTables := hOtherRun.tables) (cost := cost) (hNM := hKM) (anchor := i)
        (hScan := hScan) (hRange := hRange) (hRows := fun k hk l own right => (hRows k hk l own
            right).symm)
        (hLow := fun u _ _ => (rank_certification_marginal_threshold_band
          hbound (rankCertificationSequence u)).1)
        (hHigh := fun u _ _ => (rank_certification_marginal_threshold_band
          hbound (rankCertificationSequence u)).2)
        k hik (by change k.val < K at hkl; omega) l (if k ∈ T then true else false) right
      rw [← hRow] at hHigh
      have hProduct := (le_div_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos k) :
        (0 : ℚ) < lengths k)).mp hHigh
      have hNatural : 78 * lengths k ≤ (signedOcc T k).2.1.length := by exact_mod_cast hProduct
      simpa only [(hRun.signed.side T k).period_length] using hNatural

private abbrev MatchedPrefixPeriodicTailChain
    (K : ℕ)
    (words : Finset (Fin (K + 1)) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool) × List (Fin m ×
      Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin (K + 1)) → Fin (K + 1) → FreeGroup (Fin m))
    (signedOcc : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool) × List (Fin m ×
      Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin (K + 1)) → Fin (K + 1) → FreeGroup (Fin m))
    (cost : Fin (K + 1) → Bool → Bool → Bool → ℚ)
    (interacts : Fin (K + 1) → Fin (K + 1) → Prop) : Prop :=
    let last : Fin (K + 1) := Fin.last K
    ∀ (_ : ∀ (i : Fin (K + 1)), i ≤ last),
    ∀ (_ : ∀ k ≤ 1, RankCoreHypotheses m n k triangles),
    ∀ (hKM : K + 1 ≤ M),
    ∀ (_ : ∀ (q : Fin K),
      (otherFamilyOcc ∅ (Fin.castLE hKM q.castSucc)).1 = (familyOcc ∅ q.castSucc).1 ∧
        (otherFamilyOcc ∅ (Fin.castLE hKM q.castSucc)).2.1 = (familyOcc ∅ q.castSucc).2.1 ∧
          otherFamilyRoots ∅ (Fin.castLE hKM q.castSucc) = familyRoots ∅ q.castSucc),
    ∀ (_ : (familyOcc ∅ (Fin.last K)).2.2 = [] ∨
      (otherFamilyOcc ∅ (Fin.castLE hKM (Fin.last K))).2.1 = (familyOcc ∅ (Fin.last K)).2.1 ∧
        ((∃ c J, c ^ n ∈ relators n 2 ∧ (familyOcc ∅ (Fin.last K)).2.2 <:+: (List.replicate J
      c.toWord).flatten) ∨
          ∃ G w newTail c J,
            (familyOcc ∅ (Fin.last K)).2.2 = G ++ w ∧
              (otherFamilyOcc ∅ (Fin.castLE hKM (Fin.last K))).2.2 = G ++ newTail ∧
                c ^ n ∈ relators n 2 ∧
                  w <:+: (List.replicate J c.toWord).flatten ∧
                    ∀ (next : Fin M),
                      Fin.castLE hKM (Fin.last K) ⋖ next →
                        ∃ after,
                          (otherFamilyOcc ∅ next).1 =
                            (otherFamilyOcc ∅ (Fin.castLE hKM (Fin.last K))).1 ++
                                  (otherFamilyOcc ∅ (Fin.castLE hKM (Fin.last K))).2.1 ++
                                G ++
                              after)),
    let otherLast : Fin M := Fin.castLE hKM last
    ∀ (_ : ∀ (i : Fin (K + 1)), signedOcc ∅ i = familyOcc ∅ i ∧ signedRoots ∅ i = familyRoots
      ∅ i),
    ∀ (_ : ∀ (i : Fin M), otherSignedOcc ∅ i = otherFamilyOcc ∅ i ∧ otherSignedRoots ∅ i =
      otherFamilyRoots ∅ i),
    ∀ (_ : ∀ (q : Fin K) (l own right : Bool),
      otherCost (Fin.castLE hKM q.castSucc) l own right = cost (Fin.castLE (le_refl (K + 1))
      q.castSucc) l own right),
    ∀ (_ : ∀ (i : Fin (K + 1)), (↑i : ℕ) + 1 < K + 1 → ∀ (l own q : Bool), otherCost
      (Fin.castLE hKM i) l own q = cost i l own q),
    let f : Fin K → Fin (K + 1) := fun q => q.castSucc
    let g : Fin K → Fin M := fun q => Fin.castLE hKM q.castSucc
    ∀ (tailFalse : List (Fin m × Bool)),
    ∀ (otherTailFalse : List (Fin m × Bool)),
    ∀ (_ : ∀ (T : Finset (Fin K)),
      ∃ Q,
        (words (Finset.image f T)).toWord = Q ++ (List.replicate 15 (signedRoots ∅
      last).toWord).flatten ++ tailFalse ∧
          (otherWords (Finset.image g T)).toWord =
              Q ++ (List.replicate 15 (signedRoots ∅ last).toWord).flatten ++ otherTailFalse ∧
            (∀ (k : Fin K),
                (signedOcc (Finset.image f T) (f k)).1.length + (signedOcc (Finset.image f T)
      (f k)).2.1.length <
                  (Q ++ (List.replicate 15 (signedRoots ∅ last).toWord).flatten).length) ∧
              ∀ (k : Fin K),
                (signedOcc (Finset.image f T) (f k)).1 = (otherSignedOcc (Finset.image g T) (g
      k)).1 ∧
                  (signedOcc (Finset.image f T) (f k)).2.1 = (otherSignedOcc (Finset.image g
      T) (g k)).2.1 ∧
                    signedRoots (Finset.image f T) (f k) = otherSignedRoots (Finset.image g T)
      (g k)),
    ∀ (_ : ∀ (i j : Fin K),
      interacts (Fin.castLE (Nat.le_succ K) i) (Fin.castLE (Nat.le_succ K) j) ↔
        otherInteracts (Fin.castLE (LE.le.trans (Nat.le_succ K) hKM) i) (Fin.castLE
      (LE.le.trans (Nat.le_succ K) hKM) j)),
    ∀ (_ : ∀ (T : Finset (Fin (K + 1))), ∀ i ∉ T, (familyOcc T i).2.1.length ≤ (n - 46) *
      (familyRoots T i).toWord.length),
    ∀ (_ : (otherFamilyOcc ∅ otherLast).2.1 = (familyOcc ∅ last).2.1 →
      ∀ (i : Fin (K + 1)),
        (signedOcc ∅ i).1 = (otherSignedOcc ∅ (Fin.castLE hKM i)).1 ∧
          (signedOcc ∅ i).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM i)).2.1 ∧
            signedRoots ∅ i = otherSignedRoots ∅ (Fin.castLE hKM i)),
    ∃ last : Fin (K + 1), (∀ k : Fin (K + 1), k ≤ last) ∧
      ∃ G w : List (Fin m × Bool), ∃ period : FreeGroup (Fin m), ∃ J : ℕ,
        (signedOcc ∅ last).2.2 = G ++ w ∧
        (∃ c : Fin m × Bool, G = List.replicate G.length c) ∧
        period ^ n ∈ relators n 2 ∧ w <:+: (List.replicate J period.toWord).flatten ∧
        ∀ i : Fin (K + 1), choice i.val = true →
          (∀ j k : Fin (K + 1), j ⋖ k → i ≤ j → k ≤ last → interacts j k) ∧
          ∀ k : Fin (K + 1), i < k → k < last → ∀ T : Finset (Fin (K + 1)),
            78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length

include otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hOtherRun hm
    hn hbound hprev hOtherFalse in
private theorem periodic_tail_and_chain_of_matched_prefix
    (K : ℕ) (lengths : Fin (K + 1) → ℕ) (cores : Fin (K + 1) → List (Fin m × Bool))
    (coreRoots : Fin (K + 1) → FreeGroup (Fin m))
    (words : Finset (Fin (K + 1)) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool) × List (Fin m ×
      Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin (K + 1)) → Fin (K + 1) → FreeGroup (Fin m))
    (familyLeft : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool))
    (familyRight : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool))
    (sideOcc : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool) × List (Fin m × Bool)
      × List (Fin m × Bool))
    (sideRoots : Finset (Fin (K + 1)) → Fin (K + 1) → FreeGroup (Fin m))
    (signedOcc : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool) × List (Fin m ×
      Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin (K + 1)) → Fin (K + 1) → FreeGroup (Fin m))
    (signedLeft : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool))
    (signedRight : Finset (Fin (K + 1)) → Fin (K + 1) → List (Fin m × Bool))
    (sideCores : Fin (K + 1) → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin (K + 1) → Bool → FreeGroup (Fin m))
    (cost : Fin (K + 1) → Bool → Bool → Bool → ℚ)
    (interacts : Fin (K + 1) → Fin (K + 1) → Prop) (allowedLeft : Fin (K + 1) → Bool → Prop)
    (allowedRight : Fin (K + 1) → Bool → Prop)
    (minimum : Fin (K + 1) → Bool → Bool × Bool)
    (corners : Fin (K + 1) → Bool → Finset (Fin (K + 1)))
    (hRun : RankWinnerRunHypotheses m n 2 (K + 1) A lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)
    (hTrue : ∃ i : Fin (K + 1), choice i.val = true) :
    MatchedPrefixPeriodicTailChain (m := m) (n := n) (M := M) (otherFamilyOcc := otherFamilyOcc)
      (otherFamilyRoots := otherFamilyRoots) (otherWords := otherWords) (otherSignedOcc :=
      otherSignedOcc) (otherSignedRoots := otherSignedRoots) (otherCost := otherCost)
      (otherInteracts := otherInteracts) (choice := choice) (triangles := triangles) K words
      familyOcc familyRoots signedOcc signedRoots cost interacts := by
  unfold MatchedPrefixPeriodicTailChain
  classical
  intro last hLast hCore hKM hEarlierFamily hTailCases otherLast hOldOriginal hNewOriginal
    hCostBefore hRows f g tailFalse otherTailFalse hUnturnedCube hEdgesSmall hUpper
    hFullInitial
  have hTail : ∃ G w : List (Fin m × Bool), ∃ period : FreeGroup (Fin m), ∃ J : ℕ,
      (signedOcc ∅ last).2.2 = G ++ w ∧
      (∃ c : Fin m × Bool, G = List.replicate G.length c) ∧
      period ^ n ∈ relators n 2 ∧ w <:+: (List.replicate J period.toWord).flatten := by
    rcases hTailCases with hEmpty | ⟨hBody, hCases⟩
    · refine ⟨[], [], signedRoots ∅ last, 0, ?_, ?_, (hRun.signed.side ∅ last).relator,
        List.nil_infix⟩
      · simpa only [(hOldOriginal last).1, hEmpty, List.nil_append]
      · exact ⟨(⟨0, by omega⟩, false), by simp⟩
    · rcases hCases with ⟨period, J, hPeriod, hTailPeriod⟩ | ⟨G, w, newTail, period, J,
          hOldRight, hNewRight, hPeriod, hw, hNextStarts⟩
      · refine ⟨[], (signedOcc ∅ last).2.2, period, J, by rw [List.nil_append], ?_, hPeriod, ?_⟩
        · exact ⟨(⟨0, by omega⟩, false), by simp⟩
        · simpa only [(hOldOriginal last).1] using hTailPeriod
      · have hOldRightSigned : (signedOcc ∅ last).2.2 = G ++ w := by
          simpa only [(hOldOriginal last).1] using hOldRight
        have hNewRightSigned : (otherSignedOcc ∅ otherLast).2.2 = G ++ newTail := by
          simpa only [(hNewOriginal otherLast).1] using hNewRight
        refine ⟨G, w, period, J, hOldRightSigned, ?_, hPeriod, hw⟩
        by_contra hNot
        have hCube := rank_two_signed_complete_prefix_cubes_with_last_end
          hRun.signed hOtherRun.signed hUpper hm hn hbound hprev
          (le_refl (K + 1)) hKM (hFullInitial hBody) G w newTail hNot hOldRightSigned
              hNewRightSigned
        have hBodyCube (T : Finset (Fin (K + 1))) (i : Fin (K + 1)) :
            (signedOcc (T.image (Fin.castLE (le_refl (K + 1)))) i).2.1 =
                (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM i)).2.1 ∧
            signedRoots (T.image (Fin.castLE (le_refl (K + 1)))) i =
                otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM i) := by
          obtain ⟨Q, _hWord, _hOtherWord, _hLastEnd, hData⟩ := hCube T
          exact (hData i).2
        have hFalseRows (i : Fin (K + 1)) (l own : Bool) :
            otherCost (Fin.castLE hKM i) l own false = cost i l own false := by
          exact ((rank_neighbor_rows_eq_of_signed_prefix_cube_with_original_right_bit
            hRun.signed hOtherRun.signed hRun.tables hOtherRun.tables
            (le_refl (K + 1)) hKM hBodyCube i).2 own l).2
        have hEdges := rank_interactions_eq_of_signed_prefix_cube hRun.signed hOtherRun.signed
          rankCertificationSequence interacts otherInteracts allowedLeft allowedRight
              otherAllowedLeft
          otherAllowedRight hRun.policy hOtherRun.policy (le_refl (K + 1)) hKM
          (fun T i => (hBodyCube T i).1)
        have hClosedOld (i k : Fin (K + 1)) (_hCover : i ⋖ k)
            (_hi : i.val < K + 1) (hk : K + 1 ≤ k.val) : ¬interacts i k := by
          have := k.isLt
          omega
        have hClosedNew (i k : Fin M) (hCover : i ⋖ k)
            (hi : i.val < K + 1) (hk : K + 1 ≤ k.val) : ¬otherInteracts i k := by
          intro hEssential
          have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hCover)
          have hiLast : i = otherLast := Fin.ext (by change i.val = K; omega)
          subst i
          obtain ⟨after, hAfter⟩ := hNextStarts k hCover
          have hGap : (otherSignedOcc ∅ k).1 = (otherSignedOcc ∅ otherLast).1 ++
              (otherSignedOcc ∅ otherLast).2.1 ++ (G ++ after) := by
            simpa only [(hNewOriginal k).1, (hNewOriginal otherLast).1, List.append_assoc] using
                hAfter
          obtain ⟨letter, hConstant, _hBalanced⟩ := rank_two_essential_gap_is_balanced_constant
            hm hn hbound hprev hOtherRun.family hOtherRun.signed hOtherRun.policy
            otherLast k hCover.lt hEssential (G ++ after) hGap
          apply hNot
          refine ⟨letter, eq_replicate_of_infix_constant_run (K := (G ++ after).length) ?_⟩
          rw [← hConstant]
          exact List.infix_append_left
        obtain ⟨i, hiTrue⟩ := hTrue
        obtain ⟨Q, hOldWord, hNewWord, hLastEnd, _hData⟩ := hCube {i}
        simp only [Finset.image_singleton, Fin.castLE_refl] at hOldWord hNewWord hLastEnd
        have hInside : (signedOcc {i} i).1.length + (signedOcc {i} i).2.1.length < Q.length := by
          by_cases hi : i = last
          · simpa only [hi] using hLastEnd
          · have hiLt : i < last := lt_of_le_of_ne (hLast i) hi
            exact ((show IsMaximalRankOccurrence _ _ _ _ _ _ from (hRun.signed.side
                {i} i).maximal).end_lt_of_start_lt (words {i}) _ _ _ _ _ _
              (hRun.signed.side {i} last).maximal (hRun.signed.ordered {i} hiLt)).trans hLastEnd
        have hBase : (familyOcc ∅ i).1 = (otherFamilyOcc ∅ (Fin.castLE hKM i)).1 ∧
            (familyOcc ∅ i).2.1 = (otherFamilyOcc ∅ (Fin.castLE hKM i)).2.1 ∧
            familyRoots ∅ i = otherFamilyRoots ∅ (Fin.castLE hKM i) := by
          simpa only [(hOldOriginal i).1, (hOldOriginal i).2,
            (hNewOriginal (Fin.castLE hKM i)).1, (hNewOriginal (Fin.castLE hKM i)).2]
            using hFullInitial hBody i
        have hEqual := rank_two_prefix_winner_choices_eq_of_closed_boundary
          (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
          (hprev := hprev) (hKN := le_refl (K + 1)) (hKM := hKM)
          (hRows := hRows) (hFalseRows := hFalseRows) (hEdges := hEdges) (j := i) (hBase := hBase)
          (common := Q) (tailOld := w) (tailNew := newTail) (hOldWord := hOldWord)
          (hNewWord := hNewWord) (hInside := hInside) (hClosedOld := hClosedOld)
              (hClosedNew := hClosedNew)
        have hFalse : otherChoice i.val = false := by
          simpa only [Fin.val_castLE] using hOtherFalse (Fin.castLE hKM i)
        rw [hiTrue, hFalse] at hEqual
        cases hEqual
  exact chain_of_periodic_tail
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc
    otherSignedRoots otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots
    otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
    choice otherChoice hOtherRun hm hn hbound hprev hOtherFalse K lengths cores coreRoots words
      familyOcc familyRoots
    familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
    sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners hRun
    hLast hCore hKM hEarlierFamily hCostBefore hRows tailFalse otherTailFalse hUnturnedCube
    hEdgesSmall hTail

end exists_rank_two_changed_prefix_final_chain_and_periodic_tail

open exists_rank_two_changed_prefix_final_chain_and_periodic_tail

include hRun hOtherRun hm hn hbound hprev hPrefix hOtherFalse hTrue in
private theorem exists_rank_two_changed_prefix_final_chain_and_periodic_tail :
    ∃ last : Fin N, (∀ k : Fin N, k ≤ last) ∧
      ∃ G w : List (Fin m × Bool), ∃ period : FreeGroup (Fin m), ∃ J : ℕ,
        (signedOcc ∅ last).2.2 = G ++ w ∧
        (∃ c : Fin m × Bool, G = List.replicate G.length c) ∧
        period ^ n ∈ relators n 2 ∧ w <:+: (List.replicate J period.toWord).flatten ∧
        ∀ i : Fin N, choice i.val = true →
          (∀ j k : Fin N, j ⋖ k → i ≤ j → k ≤ last → interacts j k) ∧
          ∀ k : Fin N, i < k → k < last → ∀ T : Finset (Fin N),
            78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length := by
  classical
  cases N with
  | zero => obtain ⟨i, _⟩ := hTrue; exact Fin.elim0 i
  | succ K =>
    let last := Fin.last K
    have hLast : ∀ i : Fin (K + 1), i ≤ last := by
      intro i
      change i.val ≤ K
      omega
    have hCore : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
      fun k hk => (hprev k hk).toRankCoreHypotheses
    obtain ⟨hKM, hEarlierFamily, hLastLeft, hLastRoot, _hLastBodyPrefix, hTailCases⟩ :=
      rank_prefix_original_last_tail_cuts hRun.family hOtherRun.family hm hn hbound hCore hPrefix
    let otherLast := Fin.castLE hKM last
    have hOldOriginal (i : Fin (K + 1)) := (hRun.signed.side ∅ i).unprocessed (by simp)
    have hNewOriginal (i : Fin M) := (hOtherRun.signed.side ∅ i).unprocessed (by simp)
    have hEarlier (q : Fin K) :
        (signedOcc ∅ q.castSucc).1 = (otherSignedOcc ∅ (Fin.castLE hKM q.castSucc)).1 ∧
        (signedOcc ∅ q.castSucc).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM q.castSucc)).2.1 ∧
        signedRoots ∅ q.castSucc = otherSignedRoots ∅ (Fin.castLE hKM q.castSucc) := by
      refine ⟨?_, ?_, ?_⟩
      · simpa only [(hOldOriginal q.castSucc).1, (hNewOriginal (Fin.castLE hKM q.castSucc)).1]
          using (hEarlierFamily q).1.symm
      · simpa only [(hOldOriginal q.castSucc).1, (hNewOriginal (Fin.castLE hKM q.castSucc)).1]
          using (hEarlierFamily q).2.1.symm
      · simpa only [(hOldOriginal q.castSucc).2, (hNewOriginal (Fin.castLE hKM q.castSucc)).2]
          using (hEarlierFamily q).2.2.symm
    have hOwner : (signedOcc ∅ last).1 = (otherSignedOcc ∅ otherLast).1 ∧
        signedRoots ∅ last = otherSignedRoots ∅ otherLast := by
      refine ⟨?_, ?_⟩
      · simpa only [(hOldOriginal last).1, (hNewOriginal otherLast).1] using hLastLeft.symm
      · simpa only [(hOldOriginal last).2, (hNewOriginal otherLast).2] using hLastRoot.symm
    have hCostBefore := rank_two_all_neighbor_cost_rows_before_last_of_initial_matching
      (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
      (hprev := hCore) (hKN := le_refl (K + 1)) (hKM := hKM)
      (hOwner := hOwner) (hInitial := hEarlier)
    have hRows (i : Fin (K + 1)) (hi : i.val + 1 < K + 1) (l own q : Bool) :
        otherCost (Fin.castLE hKM i) l own q = cost i l own q := by
      let k : Fin K := ⟨i.val, by omega⟩
      have hCast : k.castSucc = i := Fin.ext rfl
      simpa only [hCast, Fin.castLE_refl] using hCostBefore k l own q
    let f : Fin K → Fin (K + 1) := fun q => q.castSucc
    let g : Fin K → Fin M := fun q => Fin.castLE hKM q.castSucc
    have hf : StrictMono f := by intro i j hij; exact hij
    have hg : StrictMono g := by intro i j hij; exact hij
    have hMoving := rank_two_signed_earlier_prefix_cubes_at_last_bit
      (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
      (hprev := hCore) (f := f) (g := g) (hf := hf) (hg := hg) (j := last)
      (otherJ := otherLast) (hBefore := fun q => q.isLt) (hOtherBefore := fun q => q.isLt)
      (hOwner := hOwner) (hInitial := hEarlier)
    obtain ⟨tailFalse, otherTailFalse, hUnturnedCube⟩ := hMoving false
    simp only [Bool.false_eq_true, ite_false, Finset.union_empty] at hUnturnedCube
    have hSmallCube (T : Finset (Fin K)) (q : Fin K) :
        (signedOcc (T.image (Fin.castLE (Nat.le_succ K))) (Fin.castLE (Nat.le_succ K) q)).2.1 =
          (otherSignedOcc (T.image (Fin.castLE ((Nat.le_succ K).trans hKM)))
            (Fin.castLE ((Nat.le_succ K).trans hKM) q)).2.1 := by
      obtain ⟨Q, _hWord, _hOtherWord, _hEnd, hData⟩ := hUnturnedCube T
      exact (hData q).2.1
    have hEdgesSmall := rank_interactions_eq_of_signed_prefix_cube hRun.signed hOtherRun.signed
      rankCertificationSequence interacts otherInteracts allowedLeft allowedRight otherAllowedLeft
      otherAllowedRight hRun.policy hOtherRun.policy (Nat.le_succ K)
      ((Nat.le_succ K).trans hKM) hSmallCube
    have hUpper (T : Finset (Fin (K + 1))) (i : Fin (K + 1)) (hi : i ∉ T) :
        (familyOcc T i).2.1.length ≤ (n - 46) * (familyRoots T i).toWord.length := by
      have hActive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
      simpa only [(hRun.family.stage T).period_length i hActive] using
        (hRun.family.stage T).upper_le_n_sub_fortysix hActive
    have hFullInitial
        (hBody : (otherFamilyOcc ∅ otherLast).2.1 = (familyOcc ∅ last).2.1)
        (i : Fin (K + 1)) :
        (signedOcc ∅ i).1 = (otherSignedOcc ∅ (Fin.castLE hKM i)).1 ∧
        (signedOcc ∅ i).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM i)).2.1 ∧
        signedRoots ∅ i = otherSignedRoots ∅ (Fin.castLE hKM i) := by
      by_cases hi : i = last
      · subst i
        refine ⟨hOwner.1, ?_, hOwner.2⟩
        change (signedOcc ∅ last).2.1 = (otherSignedOcc ∅ otherLast).2.1
        rw [(hOldOriginal last).1, (hNewOriginal otherLast).1]
        exact hBody.symm
      · have hiVal : i.val < K := by
          by_contra hNot
          exact hi (Fin.ext (by change i.val = K; have := i.isLt; omega))
        let q : Fin K := ⟨i.val, hiVal⟩
        have hq : q.castSucc = i := Fin.ext rfl
        simpa only [hq] using hEarlier q
    exact periodic_tail_and_chain_of_matched_prefix
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc
      otherSignedRoots otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots
      otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
      choice otherChoice hOtherRun hm hn hbound hprev hOtherFalse K lengths cores coreRoots words
      familyOcc
      familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
      signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum
      corners hRun hTrue hLast hCore hKM hEarlierFamily hTailCases hOldOriginal hNewOriginal
      hCostBefore hRows tailFalse otherTailFalse hUnturnedCube hEdgesSmall hUpper hFullInitial

end
variable {lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
  sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
  cost interacts allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots
  otherWords otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc
      otherSideRoots
  otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots
  otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice
      otherChoice}

end RankTwoPrefixDecisionEscape

private theorem exists_rank_two_prefix_wide_observed_region
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)
    (hset : RankCanonicalSetHypotheses m n 2)
    (A a p₀ e₁ e₃ W p M₁ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n 2) (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n 1 a p₀ e₁ e₃)
    (hwinner : IsRankWinnerOutput n 2 (rankCanonicalForm n 1 a) W)
    (hframe : RankMaximalPrefixFrameHypotheses m a p₀ W p M₁ M₃)
    (v : List (Fin m × Bool)) (hv : v <:+: M₃.toWord)
    (hchanged : W ≠ rankCanonicalForm n 1 a) :
    a ∈ canonicalWords n 1 ∧ ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) a ∧
    ∃ P M : FreeGroup (Fin m), W.toWord = P.toWord ++ M.toWord ∧
      v <:+: M.toWord ∧
      RankWinnerAffectedRegionHypotheses (triangles := triangles) m n 2 a W a 1 P 1 := by
  classical
  have he := hboundary.rankOne rfl
  have ha₀ : a = p₀ := by
    apply FreeGroup.toWord_injective
    simpa only [he.1, FreeGroup.toWord_one, List.append_nil] using hboundary.left
  have hFixed : rankCanonicalForm n 1 a = a := by
    apply FreeGroup.toWord_injective
    simpa only [he.2, FreeGroup.toWord_one, List.append_nil, ha₀] using hboundary.output
  rw [hFixed] at hwinner hchanged
  obtain ⟨hCan, _hRunBound, N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight,
    sideCores, sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners,
    choice, hRun, hOutput⟩ := (isRankWinnerOutput_iff n 2 a W).mp hwinner
  let mask := Finset.univ.filter (fun i : Fin N => choice i.val = true)
  have hNonempty : mask.Nonempty := by
    by_contra hNone
    have hEmpty : mask = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNone
    apply hchanged
    calc
      W = words mask := hOutput
      _ = words ∅ := congrArg words hEmpty
      _ = a := hRun.family.source
  obtain ⟨P, hPa, hPW, hRegion⟩ :=
    exists_rank_two_wide_affected_region_of_nonempty_run hRun hm hn hbound hprev hNonempty
  rw [← hOutput] at hPW hRegion
  have hPp₀ : P.toWord <+: p₀.toWord := by simpa only [← ha₀] using hPa
  have hLength := hframe.maximal_prefix P.toWord hPp₀ hPW
  have hPp : P.toWord <+: p.toWord :=
    List.prefix_of_prefix_length_le hPW ⟨M₃.toWord, hframe.word.symm⟩ hLength
  obtain ⟨S, hS⟩ := hPp
  have hWord : W.toWord = P.toWord ++ (S ++ M₃.toWord) := by
    simpa only [← hS, List.append_assoc] using hframe.word
  have hTail : S ++ M₃.toWord <:+: W.toWord := ⟨P.toWord, [], by
    simpa only [List.append_nil] using hWord.symm⟩
  have hReduced : FreeGroup.IsReduced (S ++ M₃.toWord) := FreeGroup.isReduced_toWord.infix hTail
  let M := FreeGroup.mk (S ++ M₃.toWord)
  have hM : M.toWord = S ++ M₃.toWord := by
    rw [FreeGroup.toWord_mk, hReduced.reduce_eq]
  have hBound : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) a := by
    intro hLarge
    exact not_hasLargeRankPower_of_infix (hset.bounded A hA) ha.isInfix
      (HasLargeRankPower.mono_threshold (by linarith) hLarge)
  refine ⟨hCan, hBound, P, M, by simpa only [hM] using hWord, ?_, hRegion⟩
  rw [hM]
  exact hv.trans List.infix_append_right

section

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)

include hm hn hbound hprev in
/-- Higher, the actual nonempty correction perimeter: select the actual positioned window, including
contracted or
empty endpoint pieces. Every nonperiodic piece is cropped from a supplied
prepared cap or a specific selected old correction. Their occurrence cuts,
canonical input words and tuple choices remain explicit. -/
theorem exists_nonempty_rank_two_prefix_correction_perimeter
    (hnormal : RankNormalizationHypotheses m n 2)
    (hproducts : RankProductGeometryHypotheses m n 2 triangles)
    (hset : RankCanonicalSetHypotheses m n 2)
    (A a p₀ e₁ e₃ W p M₁ M₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n 2)
    (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n 1 a p₀ e₁ e₃)
    (hwinner : IsRankWinnerOutput n 2 (rankCanonicalForm n 1 a) W)
    (hframe : RankMaximalPrefixFrameHypotheses m a p₀ W p M₁ M₃)
    (v : List (Fin m × Bool)) (hv : v <:+: M₃.toWord) (hvne : v ≠ [])
    (hsmall : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n 2 (FreeGroup.mk v) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n 2 ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length))
    (hchanged : ¬(W = rankCanonicalForm n 1 a)) :
    ∃ L u W₀ D z E W₁ w R : List (Fin m × Bool),
      RankTwoCorrectionPerimeterHypotheses m n W v L u W₀ D z E W₁ w R
        (fun B => (∃ H K p₁ q₁ X₁ d₁ d₂ d₃ : FreeGroup (Fin m),
          H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
          triangles 1 H K = (p₁, q₁, X₁, d₁, d₂, d₃) ∧
          (B <:+: d₁.toWord ∨ B <:+: d₂.toWord ∨ B <:+: d₃.toWord))) := by
  classical
  -- Keep the historical named-argument API; the actual-run proof needs no inference from these
  -- inputs.
  have _normalization := hnormal
  have _products := hproducts
  have _nonempty := hvne
  obtain ⟨hCan, hSmall, _Pwide, _Mwide, _hWideWord, _hWideObserved, _hWideRegion⟩ :=
    exists_rank_two_prefix_wide_observed_region hm hn hbound hprev hset A a p₀ e₁ e₃ W p M₁ M₃
      hA ha hboundary hwinner hframe v hv (by simpa only [not_not] using hchanged)
  have hFixed : rankCanonicalForm n 1 a = a :=
    (hprev 1 le_rfl).toRankCoreHypotheses.fixed a hCan
  have hChanged : W ≠ a := by simpa only [hFixed] using hchanged
  have hWinner : IsRankWinnerOutput n 2 a W := by simpa only [hFixed] using hwinner
  obtain ⟨_hCan, _hRunSmall, N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
      familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
      signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
      allowedLeft, allowedRight, minimum, corners, choice, hRun, hOutput⟩ :=
    (isRankWinnerOutput_iff n 2 a W).mp hWinner
  let T := Finset.univ.filter (fun i : Fin N => choice i.val = true)
  have hNonempty : T.Nonempty := by
    by_contra hNot
    have hEmpty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNot
    apply hChanged
    exact hOutput.trans (by change words T = a; rw [hEmpty, hRun.family.source])
  have hTrue : ∃ i : Fin N, choice i.val = true := by
    obtain ⟨i, hi⟩ := hNonempty
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hSelf : IsRankWinnerOutput n 2 A A := by
    simpa only [show 1 + 1 = 2 by omega] using canonical_word_has_winner_self_replay
      m n hm hn hbound 1 (by omega) triangles hprev A hA
  obtain ⟨_hAmbientCan, _hAmbientSmall, N', lengths', cores', coreRoots', words', familyOcc',
      familyRoots',
      familyLeft', familyRight', sideOcc', sideRoots', signedOcc', signedRoots',
      signedLeft', signedRight', sideCores', sideCoreRoots', cost', interacts',
      allowedLeft', allowedRight', minimum', corners', choice', hOtherRun, _hOtherOutput⟩ :=
    (isRankWinnerOutput_iff n 2 A A).mp hSelf
  have hOtherFalse := rank_winner_run_choices_false_of_canonical_source m n hm hn hbound 2
      (by omega)
    triangles hprev A hA N' lengths' cores' coreRoots' words' familyOcc' familyRoots'
    familyLeft' familyRight' sideOcc' sideRoots' signedOcc' signedRoots' signedLeft' signedRight'
    sideCores' sideCoreRoots' cost' interacts' allowedLeft' allowedRight' minimum' corners'
        choice' hOtherRun
  obtain ⟨last, hLast, G, w, period, J, hRight, hConstant, hPeriod, hw, hChains⟩ :=
    exists_rank_two_changed_prefix_final_chain_and_periodic_tail
      (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
      (hprev := hprev) (hPrefix := ha) (hOtherFalse := hOtherFalse) (hTrue := hTrue)
  let i := T.min' hNonempty
  have hi : i ∈ T := Finset.min'_mem T hNonempty
  have hFirst : ∀ k ∈ T, i ≤ k := fun k hk => Finset.min'_le T k hk
  obtain ⟨hChain, hLarge⟩ := hChains i (Finset.mem_filter.mp hi).2
  obtain ⟨left, right, hObserved⟩ := hv
  have hWord : (words T).toWord = (p.toWord ++ left) ++ v ++ right := by
    have hFrameWord := hframe.word
    rw [hOutput] at hFrameWord
    simpa only [← hObserved, List.append_assoc] using hFrameWord
  have ha₀ : a = p₀ := by
    have he := hboundary.rankOne rfl
    apply FreeGroup.toWord_injective
    simpa only [he.1, FreeGroup.toWord_one, List.append_nil] using hboundary.left
  have hBefore (P : List (Fin m × Bool)) (hSource : P <+: a.toWord)
      (hTarget : P <+: (words T).toWord) : P.length ≤ (p.toWord ++ left).length := by
    have hBeforeP := hframe.maximal_prefix P (by simpa only [ha₀] using hSource)
      (by simpa only [hOutput] using hTarget)
    simp only [List.length_append]
    omega
  have hPerimeter := exists_rank_two_prefix_perimeter_of_actual_final_chain
    (hRun := hRun) (hm := hm) (hn := hn) (hbound := hbound) (hprev := hprev)
    (hSmall := hSmall) (T := T) (i := i) (b := last) (hi := hi) (hFirst := hFirst)
    (hib := hLast i) (hLast := hLast) (hChain := hChain)
    (hLarge := fun k hik hkl => hLarge k hik hkl T)
    (G := G) (w := w) (hRight := hRight) (hConstant := hConstant)
    (period := period) (J := J) (hPeriod := hPeriod) (hw := hw)
    (outsideLeft := p.toWord ++ left) (v := v) (outsideRight := right)
    (hWord := hWord) (hBefore := hBefore) (hsmall := hsmall)
  have hOutputT : W = words T := hOutput
  rw [← hOutputT] at hPerimeter
  exact hPerimeter

end

end BurnsideX.Proof
