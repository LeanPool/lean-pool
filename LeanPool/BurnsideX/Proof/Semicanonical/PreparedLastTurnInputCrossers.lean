/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedFragments
public import LeanPool.BurnsideX.Proof.Semicanonical.CanonicalSourceBounds
public import LeanPool.BurnsideX.Proof.Turns.LongPrefixBoundaryMaximality

/-! # Bounds for occurrences crossing the last prepared turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual two-triangle raw cuts lose fewer than thirty periods.
This reads freeness modulo the PREVIOUS rank, not earlier-marker freeness. -/
theorem preparation_raw_complement_length_lt_61_of_short_retained_middle
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n s) (u middle : List (Fin m × Bool)) (K : ℕ)
    (hPeriod : u <+: (List.replicate K a.toWord).flatten)
    (hLength : u.length ≤ n * a.toWord.length)
    (hD : IsCanonicalTriangle n (s - 1) d₁ d₂ d₃)
    (hE : IsCanonicalTriangle n (s - 1) e₁ e₂ e₃)
    (hRaw : ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ middle ++ e₁.toWord)
    (hShort : middle.length < 31 * a.toWord.length) :
    ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 61 * a.toWord.length := by
  have hRoot := root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha
  have hInvRel : a⁻¹ ^ n ∈ relators n s := by
    simpa only [inv_pow] using relators_inv_of_core n s (by omega) (by omega) hprev (a ^ n) ha
  have hComplement := (complement_prefix_and_length a hRoot.2 n u K hPeriod hLength
    ((a ^ n)⁻¹ * FreeGroup.mk u) rfl).1
  have hDIn : d₂.toWord <:+: ((a ^ n)⁻¹ * FreeGroup.mk u).toWord :=
    ⟨[], middle ++ e₁.toWord, by simpa only [List.nil_append, List.append_assoc] using hRaw.symm⟩
  have hEIn : e₁.toWord <:+: ((a ^ n)⁻¹ * FreeGroup.mk u).toWord :=
    ⟨d₂.toWord ++ middle, [], by simpa only [List.append_nil, List.append_assoc] using hRaw.symm⟩
  have hDShort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound s (by omega) hprev a⁻¹ d₂ hInvRel 15 n hD.free.2.1
      d₂.toWord (List.infix_refl _) (hDIn.trans hComplement.isInfix)
  have hEShort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound s (by omega) hprev a⁻¹ e₁ hInvRel 15 n hE.free.1
      e₁.toWord (List.infix_refl _) (hEIn.trans hComplement.isInfix)
  have hRawLength := congrArg List.length hRaw
  simp only [List.length_append] at hRawLength
  simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at hDShort hEShort
  omega

/-- The actual two input traces of a selected shrinking seam turn. A short
complement of length less than 61 periods or an input containing one full
relator forces both traces above 78 periods. The two cases are kept separate, with the original
    cuts retained. -/
theorem prepared_near_full_last_turn_has_long_original_input_traces
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B H a : FreeGroup (Fin m))
    (L u R x middle y tailA headB : List (Fin m × Bool))
    (hBoundA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A)
    (hBoundB : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B)
    (hA : A.toWord = L ++ x ++ tailA) (hB : B.toWord = headB ++ y ++ R)
    (hMax : IsMaximalRankOccurrence n s H L u R)
    (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hPeriod : u <+: (List.replicate K a.toWord).flatten)
    (hSplit : u = x ++ middle ++ y)
    (hFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 46 b.toWord).flatten <:+: middle)
    (hNear : ((((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length : ℚ) <
      61 * a.toWord.length) ∨ n * a.toWord.length ≤ u.length) :
    ((n : ℚ) / 2 - 200) * a.toWord.length < (x.length : ℚ) ∧
      ((n : ℚ) / 2 - 200) * a.toWord.length < (y.length : ℚ) ∧
      78 * a.toWord.length ≤ x.length ∧ 78 * a.toWord.length ≤ y.length ∧
      ∃ leftBody leftTail rightHead rightBody : List (Fin m × Bool),
        ∃ b : FreeGroup (Fin m), ∃ I J : ℕ,
        IsMaximalRankOccurrence n s A L leftBody leftTail ∧
          leftBody <+: (List.replicate I a.toWord).flatten ∧ x <+: leftBody ∧
          IsMaximalRankOccurrence n s B rightHead rightBody R ∧
          b ^ n ∈ relators n s ∧ b.toWord.length = a.toWord.length ∧
          rightBody <+: (List.replicate J b.toWord).flatten ∧ y <:+ rightBody := by
  have hRoot := root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha
  have hWord := ((isMaximalRankOccurrence_iff n s H L u R).mp hMax).2.1
  have hReduced : FreeGroup.IsReduced u := FreeGroup.isReduced_toWord.infix
    (show u <:+: H.toWord from ⟨L, R, hWord.symm⟩)
  have hXPrefix : x <+: u := ⟨middle ++ y, by simpa only [List.append_assoc] using hSplit.symm⟩
  have hYSuffix : y <:+ u := ⟨x ++ middle, by simpa only [List.append_assoc] using hSplit.symm⟩
  have hMiddle : middle <:+: u := ⟨x, y, hSplit.symm⟩
  have hxA : x <:+: A.toWord := ⟨L, tailA, hA.symm⟩
  have hyB : y <:+: B.toWord := ⟨headB, R, hB.symm⟩
  have hxBound := rank_fractional_infix_length_le_of_bounded n s (by omega) (by omega)
    ((n : ℚ) / 2 + 46) A a hBoundA ha K x hxA (hXPrefix.isInfix.trans hPeriod.isInfix)
  have hyBound := rank_fractional_infix_length_le_of_bounded n s (by omega) (by omega)
    ((n : ℚ) / 2 + 46) B a hBoundB ha K y hyB (hYSuffix.isInfix.trans hPeriod.isInfix)
  have hMiddleShort := rank_fractional_infix_length_lt_of_rank_power_free
    m n hm hn hbound s (by omega) hprev a ha 46 K middle middle
      hFree (List.infix_refl _) (hMiddle.trans hPeriod.isInfix)
  have hMiddleQ : (middle.length : ℚ) < 46 * a.toWord.length := by exact_mod_cast hMiddleShort
  let raw := (a ^ n)⁻¹ * FreeGroup.mk u
  have hRestore : FreeGroup.mk u * raw⁻¹ = a ^ n := by
    simp only [raw, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  have hLength := (FreeGroup.toWord_mul_sublist (FreeGroup.mk u) raw⁻¹).length_le
  rw [hRestore, word_pow_of_cyclicallyReduced a hRoot.2 n] at hLength
  simp only [List.length_append, FreeGroup.toWord_inv, FreeGroup.invRev_length,
    FreeGroup.toWord_mk, hReduced.reduce_eq, PowerRemainder.length_flatten_replicate] at hLength
  have hLengthQ : (n : ℚ) * a.toWord.length ≤ (u.length : ℚ) + raw.toWord.length := by
    exact_mod_cast hLength
  have haPos : (0 : ℚ) < a.toWord.length := Nat.cast_pos.mpr
    (List.length_pos_iff.mpr (fun hz => hRoot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)))
  have hLarge : ((n : ℚ) - 61) * a.toWord.length < (u.length : ℚ) := by
    rcases hNear with hRaw | hFull
    · dsimp only [raw] at hLengthQ
      nlinarith only [hRaw, hLengthQ]
    · have hFullQ : (n : ℚ) * a.toWord.length ≤ (u.length : ℚ) := by exact_mod_cast hFull
      nlinarith only [hFullQ, haPos]
  have hSum : (u.length : ℚ) = (x.length : ℚ) + middle.length + y.length := by
    rw [hSplit, List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
  have hxSharp : ((n : ℚ) / 2 - 153) * a.toWord.length < (x.length : ℚ) := by
    nlinarith only [hLarge, hMiddleQ, hyBound, hSum]
  have hySharp : ((n : ℚ) / 2 - 153) * a.toWord.length < (y.length : ℚ) := by
    nlinarith only [hLarge, hMiddleQ, hxBound, hSum]
  have hxLong : ((n : ℚ) / 2 - 200) * a.toWord.length < (x.length : ℚ) := by
    nlinarith only [hxSharp, haPos]
  have hyLong : ((n : ℚ) / 2 - 200) * a.toWord.length < (y.length : ℚ) := by
    nlinarith only [hySharp, haPos]
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hMargin : (78 : ℚ) ≤ (n : ℚ) / 2 - 153 := by linarith only [hnQ]
  have hx78 : 78 * a.toWord.length ≤ x.length := by
    exact_mod_cast ((mul_le_mul_of_nonneg_right hMargin (Nat.cast_nonneg
        a.toWord.length)).trans_lt hxSharp).le
  have hy78 : 78 * a.toWord.length ≤ y.length := by
    exact_mod_cast ((mul_le_mul_of_nonneg_right hMargin (Nat.cast_nonneg
        a.toWord.length)).trans_lt hySharp).le
  obtain ⟨leftBody, leftTail, I, hMaxA, hPeriodA, hxBody⟩ :=
    exists_maximal_rank_occurrence_of_long_prefix_at_same_left_letter
      m n hm hn hbound s (by omega) hprev H A L u R x L tailA hMax a ha K hPeriod
        hXPrefix (by omega) rfl hA
  obtain ⟨c, Kinv, hc, hcLength, hInvPeriod⟩ := exists_inverse_rank_fractional_prefix
    m n hm hn hbound s (by omega) hprev a ha u K hPeriod
  have hInvMax := hMax.inv m n hm hn hbound s hprev
  have hInvY : FreeGroup.invRev y <+: FreeGroup.invRev u := invRev_isSuffix hYSuffix
  have hInvWord : B⁻¹.toWord = FreeGroup.invRev R ++ FreeGroup.invRev y ++ FreeGroup.invRev
      headB := by
    simp only [FreeGroup.toWord_inv, hB, FreeGroup.invRev_append, List.append_assoc]
  obtain ⟨rightBodyInv, rightTailInv, Jinv, hMaxBInv, hPeriodBInv, hyBodyInv⟩ :=
    exists_maximal_rank_occurrence_of_long_prefix_at_same_left_letter
      m n hm hn hbound s (by omega) hprev H⁻¹ B⁻¹
        (FreeGroup.invRev R) (FreeGroup.invRev u) (FreeGroup.invRev L)
        (FreeGroup.invRev y) (FreeGroup.invRev R) (FreeGroup.invRev headB)
        hInvMax c hc Kinv hInvPeriod hInvY
        (by simpa only [hcLength, FreeGroup.invRev_length] using
          (Nat.mul_le_mul_right a.toWord.length (by omega : 16 ≤ 78)).trans hy78)
        rfl hInvWord
  obtain ⟨b, J, hb, hbLength, hPeriodB⟩ := exists_inverse_rank_fractional_prefix
    m n hm hn hbound s (by omega) hprev c hc rightBodyInv Jinv hPeriodBInv
  have hMaxB := hMaxBInv.inv m n hm hn hbound s hprev
  have hyBody : y <:+ FreeGroup.invRev rightBodyInv := by
    simpa only [FreeGroup.invRev_invRev] using invRev_isPrefix hyBodyInv
  refine ⟨hxLong, hyLong, hx78, hy78, leftBody, leftTail,
    FreeGroup.invRev rightTailInv, FreeGroup.invRev rightBodyInv, b, I, J,
    hMaxA, hPeriodA, hxBody, ?_, hb, hbLength.trans hcLength, hPeriodB, hyBody⟩
  simpa only [inv_inv, FreeGroup.invRev_invRev] using hMaxB

/-- Read the actual final step of the retained preparation history. Its
old frontier is a literal prefix/suffix of the original inputs; its old
middle is46-free. The zero-step alternative retains the original cuts. -/
theorem RankPreparedProductHypotheses.initial_or_selected_last_step_with_original_contexts
    {m n s : ℕ} {κ : ℚ}
    {A B p₀ q₀ X C L Q R U V : FreeGroup (Fin m)}
    (h : RankPreparedProductHypotheses m n s κ A B p₀ q₀ X C L Q R U V) :
    (C = rankCanonicalForm n (s - 1) (A * B) ∧ L = p₀ ∧ R = q₀) ∨
      ∃ H P M S : FreeGroup (Fin m),
        RankProductPreparationStepHypotheses m n s (κ + 46) H C P M S L Q R ∧
        P.toWord <+: A.toWord ∧ S.toWord <:+ B.toWord ∧
        ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
          ¬(List.replicate 46 b.toWord).flatten <:+: M.toWord := by
  obtain ⟨N, H, P, M, S, hH₀, hP₀, hS₀, hH, hP, hM, hS,
    hStates, hFree, hSteps⟩ := h.selected_run
  by_cases hN : N = 0
  · subst N
    exact Or.inl ⟨hH.symm.trans hH₀, hP.symm.trans hP₀, hS.symm.trans hS₀⟩
  · have hLast : N - 1 < N := by omega
    have hSucc : N - 1 + 1 = N := by omega
    have hNotBefore : ¬N < N := Nat.lt_irrefl N
    have hStep : RankProductPreparationStepHypotheses m n s (κ + 46)
        (H (N - 1)) C (P (N - 1)) (M (N - 1)) (S (N - 1)) L Q R := by
      simpa only [hSucc, ite_eq_right hNotBefore, hH, hP, hM, hS] using hSteps (N - 1) hLast
    obtain ⟨_hCan, _hWord, hPP₀, hSS₀, _hMiddle⟩ := hStates (N - 1) (by omega)
    obtain ⟨e₁, e₂, e₃, hTriangle⟩ := h.old_triangle
    obtain ⟨_hTriangle, hLeft, hRight, _hReduced, _hOutput⟩ :=
      (triangleRealizes_iff n (s - 1) A B p₀ q₀ X e₁ e₂ e₃).mp hTriangle
    have hP₀A : p₀.toWord <+: A.toWord := ⟨e₁.toWord ++ X.toWord, by
      simpa only [List.append_assoc] using hLeft.symm⟩
    have hS₀B : q₀.toWord <:+ B.toWord := ⟨X⁻¹.toWord ++ e₂.toWord, by
      simpa only [List.append_assoc] using hRight.symm⟩
    exact Or.inr ⟨H (N - 1), P (N - 1), M (N - 1), S (N - 1), hStep,
      hPP₀.trans hP₀A, hSS₀.trans hS₀B, hFree (N - 1) hLast⟩

/-- The same last preparation step supplies either a central
C-occurrence of at least 31 periods with its two triangle cuts, or the two original-input
crossers at the original source endpoints. A full-relator input is handled
before the proper negative-complement case. -/
theorem RankPreparedProductHypotheses.initial_or_last_center_or_input_crossers_with_geometry
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    {A B p₀ q₀ X C L Q R U V : FreeGroup (Fin m)}
    (h : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (hA : A ∈ canonicalWords n s) (hB : B ∈ canonicalWords n s) :
    (C = rankCanonicalForm n (s - 1) (A * B) ∧ L = p₀ ∧ R = q₀) ∨
      ∃ H P M S : FreeGroup (Fin m),
        ∃ L₀ u R₀ x y tailA headB : List (Fin m × Bool),
          ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
        RankProductPreparationStepHypotheses m n s (((n : ℚ) / 2 + 46) + 46)
          H C P M S L Q R ∧
        IsMaximalRankOccurrence n s H L₀ u R₀ ∧ a ^ n ∈ relators n s ∧
        u <+: (List.replicate K a.toWord).flatten ∧
        C = rankCanonicalForm n (s - 1)
          (FreeGroup.mk L₀ * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R₀) ∧
        P.toWord = L₀ ++ x ∧ S.toWord = y ++ R₀ ∧ u = x ++ M.toWord ++ y ∧
        x ≠ [] ∧ y ≠ [] ∧
        A.toWord = L₀ ++ x ++ tailA ∧ B.toWord = headB ++ y ++ R₀ ∧
        ((u = (List.replicate n a.toWord).flatten ++
        ((a ^ n)⁻¹ * FreeGroup.mk u).toWord ∧
        L.toWord = L₀ ∧ R.toWord = R₀ ∧
        Q.toWord = ((a ^ n)⁻¹ * FreeGroup.mk u).toWord) ∨
        (((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length ∧
        ∃ D E : FreeGroup (Fin m),
        Q.toWord = D.toWord ++ E.toWord ∧
        IsPowerFreeModulo n (s - 1) 15 D ∧ IsPowerFreeModulo n (s - 1) 15 E ∧
        ((∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: Q.toWord) ∨
        (∃ d : FreeGroup (Fin m), IsPowerFreeModulo n (s - 1) 15 d ∧
        L₀ = L.toWord ++ d.toWord) ∨
        (∃ e : FreeGroup (Fin m), IsPowerFreeModulo n (s - 1) 15 e ∧
        R₀ = e.toWord ++ R.toWord))) ∨
        (∃ d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ middle : List (Fin m × Bool),
        IsCanonicalTriangle n (s - 1) d₁ d₂ d₃ ∧
        IsCanonicalTriangle n (s - 1) e₁ e₂ e₃ ∧ middle ≠ [] ∧
        L₀ = L.toWord ++ d₁.toWord ∧ R₀ = e₂.toWord ++ R.toWord ∧
        ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ middle ++ e₁.toWord ∧
        Q.toWord = d₃.toWord ++ middle ++ e₃.toWord)) ∧
        ((∃ d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ middle : List (Fin m × Bool),
          IsCanonicalTriangle n (s - 1) d₁ d₂ d₃ ∧
          IsCanonicalTriangle n (s - 1) e₁ e₂ e₃ ∧
          L₀ = L.toWord ++ d₁.toWord ∧ R₀ = e₂.toWord ++ R.toWord ∧
          ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ middle ++ e₁.toWord ∧
          Q.toWord = d₃.toWord ++ middle ++ e₃.toWord ∧
          31 * a.toWord.length ≤ middle.length ∧
          ∃ centerL addedLeft addedRight centerR : List (Fin m × Bool),
            ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
            IsMaximalRankOccurrence n s C centerL (addedLeft ++ middle ++ addedRight) centerR ∧
            b ^ n ∈ relators n s ∧
            addedLeft ++ middle ++ addedRight <+: (List.replicate J b.toWord).flatten ∧
            b.toWord.length = a.toWord.length ∧
            L.toWord ++ d₃.toWord = centerL ++ addedLeft ∧
            e₃.toWord ++ R.toWord = addedRight ++ centerR ∧
            addedLeft.length < 15 * a.toWord.length ∧ addedRight.length < 15 * a.toWord.length) ∨
        (((n : ℚ) / 2 - 200) * a.toWord.length < (x.length : ℚ) ∧
          ((n : ℚ) / 2 - 200) * a.toWord.length < (y.length : ℚ) ∧
          78 * a.toWord.length ≤ x.length ∧ 78 * a.toWord.length ≤ y.length ∧
          ∃ leftBody leftTail rightHead rightBody : List (Fin m × Bool),
            ∃ b : FreeGroup (Fin m), ∃ I J : ℕ,
            IsMaximalRankOccurrence n s A L₀ leftBody leftTail ∧
            leftBody <+: (List.replicate I a.toWord).flatten ∧ x <+: leftBody ∧
            IsMaximalRankOccurrence n s B rightHead rightBody R₀ ∧
            b ^ n ∈ relators n s ∧ b.toWord.length = a.toWord.length ∧
            rightBody <+: (List.replicate J b.toWord).flatten ∧ y <:+ rightBody)) := by
  have hCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hBoundA := (canonical_source_previous_rank_and_winner_bound
    m n hm hn hbound s hs triangles hprev A hA).2
  have hBoundB := (canonical_source_previous_rank_and_winner_bound
    m n hm hn hbound s hs triangles hprev B hB).2
  rcases h.initial_or_selected_last_step_with_original_contexts with hZero |
      ⟨H, P, M, S, hStep, hPA, hSB, hFree⟩
  · exact Or.inl hZero
  · obtain ⟨L₀, u, R₀, x, y, a, K, hMax, ha, hPeriod, hMeasure,
      hTarget, hP, hS, hSplit, hx, hy, hGeometry⟩ := hStep.witness
    obtain ⟨tailA, hTailA⟩ := hPA
    obtain ⟨headB, hHeadB⟩ := hSB
    have hAWord : A.toWord = L₀ ++ x ++ tailA := by
      simpa only [hP, List.append_assoc] using hTailA.symm
    have hBWord : B.toWord = headB ++ y ++ R₀ := by
      simpa only [hS, List.append_assoc] using hHeadB.symm
    refine Or.inr ⟨H, P, M, S, L₀, u, R₀, x, y, tailA, headB, a, K,
      hStep, hMax, ha, hPeriod, hTarget, hP, hS, hSplit, hx, hy, hAWord, hBWord, hGeometry, ?_⟩
    have hInputs (hNear : ((((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length : ℚ) <
        61 * a.toWord.length) ∨ n * a.toWord.length ≤ u.length) :=
      prepared_near_full_last_turn_has_long_original_input_traces hm hn hbound hs hCore
        A B H a L₀ u R₀ x M.toWord y tailA headB hBoundA hBoundB hAWord hBWord
        hMax ha K hPeriod hSplit hFree hNear
    by_cases hFull : n * a.toWord.length ≤ u.length
    · exact Or.inr (hInputs (Or.inr hFull))
    by_cases hRawShort : ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 61 * a.toWord.length
    · exact Or.inr (hInputs (Or.inl (by exact_mod_cast hRawShort)))
    rcases hGeometry with hPositive | hShort | hTwo
    · have hLength := congrArg List.length hPositive.1
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLength
      exact False.elim (hFull (by omega))
    · exact False.elim (hRawShort (hShort.1.trans_le (Nat.mul_le_mul_right _ (by omega : 30 ≤ 61))))
    · obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, hD, hE, _hne,
        hLeft, hRight, hRaw, hOutputMiddle⟩ := hTwo
      have hULength : u.length ≤ n * a.toWord.length := by omega
      have hMiddleLong : 31 * a.toWord.length ≤ middle.length := by
        by_contra hNot
        exact hRawShort (preparation_raw_complement_length_lt_61_of_short_retained_middle
          hm hn hbound hs hCore a d₁ d₂ d₃ e₁ e₂ e₃ ha u middle K hPeriod hULength
            hD hE hRaw (by omega))
      have hWordH : H.toWord = L.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ R.toWord := by
        simpa only [hLeft, hRight, List.append_assoc] using
          ((isMaximalRankOccurrence_iff n s H L₀ u R₀).mp hMax).2.1
      have hWordC : C.toWord = L.toWord ++ d₃.toWord ++ middle ++ e₃.toWord ++ R.toWord := by
        simpa only [hOutputMiddle, List.append_assoc] using hStep.output
      have hPrefixN : u <+: (List.replicate n a.toWord).flatten :=
        prefix_replicate_of_prefix_length_le a.toWord u K n hPeriod hULength
      have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
      have hThreshold : (15 : ℚ) ≤ (n : ℚ) / 2 + 46 + 46 := by linarith only [hnQ]
      have hULong : 15 * a.toWord.length ≤ u.length := by
        exact_mod_cast ((mul_le_mul_of_nonneg_right hThreshold (Nat.cast_nonneg
            a.toWord.length)).trans hMeasure.le)
      obtain ⟨centerL, addedLeft, addedRight, centerR, b, J,
        hMaxC, hb, hPeriodC, hBLength, hLeftCut, hRightCut, hAddedLeft, hAddedRight, _, _⟩ :=
        exists_bounded_maximal_complement_prolongation m n hm hn hbound s (by omega) hCore
          H C a ((a ^ n)⁻¹ * FreeGroup.mk u) L R d₁ d₂ d₃ e₁ e₂ e₃
          hStep.canonical ha hD hE u middle hWordH hWordC hPrefixN rfl hRaw hULong (by omega)
      exact Or.inl ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, hD, hE, hLeft, hRight,
        hRaw, hOutputMiddle, hMiddleLong, centerL, addedLeft, addedRight, centerR, b, J,
        hMaxC, hb, hPeriodC, hBLength, hLeftCut, hRightCut, hAddedLeft, hAddedRight⟩

end BurnsideX.Proof
