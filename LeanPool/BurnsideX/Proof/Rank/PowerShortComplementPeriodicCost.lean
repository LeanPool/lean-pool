/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedySplicing
public import LeanPool.BurnsideX.Proof.Rank.PowerShortComplementNormalizedTurn
public import LeanPool.BurnsideX.Proof.Semicanonical.NormalizedFactorCaps
public import LeanPool.BurnsideX.Proof.Turns.MatchedNormalizationMarkBounds
public import LeanPool.BurnsideX.Proof.Turns.Prolongation
public import LeanPool.BurnsideX.Proof.Rank.PowerShortComplementMarkerFreeMass
public import LeanPool.BurnsideX.Proof.Rank.PowerShortComplementRepeatedCost

/-! # Direct original short-complement scalar budget -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem protected_source_arc_contains_guard (m n : ℕ)
  (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
  (triangles :
    ℕ →
      FreeGroup (Fin m) →
        FreeGroup (Fin m) →
          FreeGroup (Fin m) ×
            FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
              FreeGroup (Fin m))
  (B A : FreeGroup (Fin m)) (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J :
    ℕ)
  (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J) (D U : FreeGroup (Fin m))
  (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D)) (C : FreeGroup (Fin m)) (actualTail : List (Fin
    m × Bool))
  (hDword : D.toWord = u ++ actualTail) (hNextTail : actualTail <+: R) (smoothD₁ smoothD₂ smoothD₃
    : FreeGroup (Fin m))
  (middle : List (Fin m × Bool)) (hCrotation : smoothD₃.toWord ++ middle ~r C.toWord)
  (hSamePowerFamily :
    ∀ (M : ℕ),
      (rankCanonicalForm n r (U ^ (M + 1))).toWord =
        FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord ++ middle ++
              (List.replicate M (smoothD₃.toWord ++ middle)).flatten ++
            smoothD₁.toWord ++
          FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord))
  (previousPrefix : List (Fin m × Bool)) (hPreviousPrefix : previousPrefix ++ D.toWord = L)
  (sourceRightCap normalizedRightCap : FreeGroup (Fin m)) (normalizedMiddle : List (Fin m × Bool))
  (hRightCapClass :
    (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 - 1), relators n i)))
      sourceRightCap =
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 - 1), relators n i)))
        normalizedRightCap)
  (matchedTrace matchedRest canonicalBody : List (Fin m × Bool))
  (canonicalAfter : List (Fin m × Bool))
  (hMatchedRightEndpoint :
    min (matchedTrace ++ matchedRest).length normalizedMiddle.length =
      min (matchedTrace ++ canonicalAfter).length normalizedMiddle.length)
  (originalEndCap canonicalEndCap : FreeGroup (Fin m))
  (hOriginalEndCapWord :
    originalEndCap.toWord =
      List.drop ((matchedTrace ++ matchedRest).length - normalizedMiddle.length)
        sourceRightCap.toWord)
  (hCanonicalEndCapWord :
    canonicalEndCap.toWord =
      List.drop ((matchedTrace ++ canonicalAfter).length - normalizedMiddle.length)
        normalizedRightCap.toWord)
  (hOriginalTailExact :
    actualTail = List.drop (matchedTrace ++ matchedRest).length normalizedMiddle ++
      originalEndCap.toWord)
  (turnTailCut : ℕ) (beforeTail : List (Fin m × Bool))
  (hBeforeTailWord :
    U.toWord =
      beforeTail ++
          List.drop (turnTailCut - canonicalBody.length)
            (List.drop (matchedTrace ++ matchedRest).length normalizedMiddle) ++
        List.drop
          (turnTailCut -
            (canonicalBody.length + (List.drop (matchedTrace ++ matchedRest).length
              normalizedMiddle).length))
          canonicalEndCap.toWord)
  (hSmoothWord :
    U.toWord =
      FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord ++ middle ++
        (smoothD₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord)))
  (arcBefore commonArc arcAfter : List (Fin m × Bool)) (hSmoothingParts : middle = arcBefore ++
    commonArc ++ arcAfter)
  (hCommonArc :
    commonArc <:+:
      List.drop (turnTailCut - canonicalBody.length) (List.drop (matchedTrace ++
        matchedRest).length normalizedMiddle))
  (hCommonArcPosition :
    commonArc ≠ [] →
      (FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord).length +
        arcBefore.length =
          max (FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord).length
            beforeTail.length ∧
        (FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord).length +
          arcBefore.length +
            commonArc.length =
          min ((FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord).length +
            middle.length)
            (beforeTail.length +
              (List.drop (turnTailCut - canonicalBody.length)
                  (List.drop (matchedTrace ++ matchedRest).length normalizedMiddle)).length))
  (old : RankCoreHypotheses m n r triangles) (g : FreeGroup (Fin m)) (hg : g ^ n ∈ relators n (r +
    1))
  (hMarker : (List.replicate 15 g.toWord).flatten <:+: commonArc) :
  ∃ H before after T outputMiddle B',
    L = H ++ (List.replicate 15 g.toWord).flatten ++ before ∧
      R = after ++ (List.replicate 15 g.toWord).flatten ++ T ∧
        IsRankTurn n (r + 1) A B' ∧
          B' = rankCanonicalForm n r (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk
            R) ∧
            B'.toWord =
                H ++ (List.replicate 15 g.toWord).flatten ++ outputMiddle ++ (List.replicate 15
                  g.toWord).flatten ++ T ∧
              (List.replicate 15 g.toWord).flatten ++ before ++ u ++ after ~r D.toWord ∧
                (List.replicate 15 g.toWord).flatten ++ outputMiddle ~r C.toWord := by
  classical
  let retainedTail := normalizedMiddle.drop (matchedTrace ++ matchedRest).length
  let oldTail := retainedTail.drop (turnTailCut - canonicalBody.length)
  let endTail := canonicalEndCap.toWord.drop (turnTailCut - (canonicalBody.length +
    retainedTail.length))
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hG := root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) g hg
  have hRootPositive : 0 < g.toWord.length :=
    List.length_pos_iff.mpr (fun he => hG.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp he))
  have hMarkerPositive : 0 < (List.replicate 15 g.toWord).flatten.length := by
    rw [PowerRemainder.length_flatten_replicate]
    exact Nat.mul_pos (Nat.zero_lt_succ 14) hRootPositive
  have hOldTailPositive : 0 < oldTail.length :=
    hMarkerPositive.trans_le (hMarker.trans hCommonArc).length_le
  have hRetainedTailPositive : 0 < retainedTail.length :=
    lt_of_lt_of_le hOldTailPositive (List.drop_suffix _ retainedTail).length_le
  have hOriginalEndBeforeMiddle : (matchedTrace ++ matchedRest).length < normalizedMiddle.length
      := by
    exact Nat.sub_pos_iff_lt.mp (by simpa only [retainedTail, List.length_drop] using
        hRetainedTailPositive)
  have hCanonicalEndBeforeMiddle : (matchedTrace ++ canonicalAfter).length <
      normalizedMiddle.length := by
    have hMin : min (matchedTrace ++ canonicalAfter).length normalizedMiddle.length <
        normalizedMiddle.length := by
      rw [← hMatchedRightEndpoint, Nat.min_eq_left hOriginalEndBeforeMiddle.le]
      exact hOriginalEndBeforeMiddle
    exact (min_lt_iff.mp hMin).resolve_right (lt_irrefl _)
  have hOriginalEndCapEq : originalEndCap = sourceRightCap := by
    apply FreeGroup.toWord_injective
    simpa only [Nat.sub_eq_zero_of_le hOriginalEndBeforeMiddle.le, List.drop_zero] using
        hOriginalEndCapWord
  have hCanonicalEndCapEq : canonicalEndCap = normalizedRightCap := by
    apply FreeGroup.toWord_injective
    simpa only [Nat.sub_eq_zero_of_le hCanonicalEndBeforeMiddle.le, List.drop_zero] using
        hCanonicalEndCapWord
  have hEndTailWhole : endTail = normalizedRightCap.toWord := by
    have hCut : turnTailCut < canonicalBody.length + retainedTail.length := by
      have hSub : turnTailCut - canonicalBody.length < retainedTail.length :=
        Nat.sub_pos_iff_lt.mp (by simpa only [oldTail, List.length_drop] using hOldTailPositive)
      by_cases hBefore : canonicalBody.length ≤ turnTailCut
      · exact (Nat.sub_lt_iff_lt_add' hBefore).mp hSub
      · exact (Nat.lt_of_not_ge hBefore).trans_le (Nat.le_add_right _ _)
    simp only [endTail, Nat.sub_eq_zero_of_le hCut.le, List.drop_zero, hCanonicalEndCapEq]
  let smoothHead := FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord
  let smoothTail := smoothD₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator
    U.toWord)
  change U.toWord = beforeTail ++ oldTail ++ endTail at hBeforeTailWord
  let originalTailPrefix := u ++ retainedTail.take (turnTailCut - canonicalBody.length)
  have hOriginalRetainedWord : D.toWord = originalTailPrefix ++ oldTail ++ sourceRightCap.toWord
      := by
    rw [hDword, hOriginalTailExact, hOriginalEndCapEq]
    simpa only [originalTailPrefix, oldTail, List.append_assoc] using
      congrArg (fun w => u ++ w ++ sourceRightCap.toWord)
        (List.take_append_drop (turnTailCut - canonicalBody.length) retainedTail).symm
  have hOutputRetainedWord : U.toWord = beforeTail ++ oldTail ++ normalizedRightCap.toWord := by
    simpa only [hEndTailWhole] using hBeforeTailWord
  have hMatchedEndCapClass : f sourceRightCap = f normalizedRightCap := by
    have h := hRightCapClass
    rw [show r + 1 - 1 = r by omega] at h
    exact h
  have hOriginalRetainedGroup : D = FreeGroup.mk originalTailPrefix * FreeGroup.mk oldTail *
      sourceRightCap := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc] using
      congrArg FreeGroup.mk hOriginalRetainedWord
  have hOutputRetainedGroup : U = FreeGroup.mk beforeTail * FreeGroup.mk oldTail *
      normalizedRightCap := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc] using
      congrArg FreeGroup.mk hOutputRetainedWord
  have hUOldClass : f U = f ((a ^ n)⁻¹ * D) := by
    rw [hU]
    exact rankCanonicalForm_preserves_coset old _
  have hRetainedPrefixClass : f (FreeGroup.mk beforeTail) =
      f ((a ^ n)⁻¹ * FreeGroup.mk originalTailPrefix) := by
    apply mul_right_cancel (b := f (FreeGroup.mk oldTail) * f normalizedRightCap)
    have h := hUOldClass
    rw [hOriginalRetainedGroup, hOutputRetainedGroup] at h
    simpa only [map_mul, mul_assoc, hMatchedEndCapClass] using h
  have hGnot : g ^ n ∉ (⋃ i ≤ r, relators n i) := by
    simpa only [Nat.add_sub_cancel] using
      relator_not_mem_earlier_of_definition n (r + 1) (by omega) (by omega) (g ^ n) hg
  have hSquareMiddle : (rankCanonicalForm n r (U ^ 2)).toWord =
      smoothHead ++ middle ++ smoothD₃.toWord ++ middle ++ smoothTail := by
    simpa only [smoothHead, smoothTail, List.replicate_one, List.flatten_singleton,
      List.append_assoc] using hSamePowerFamily 1
  exact exists_original_rank_turn_of_positioned_smoothing_arc_guard old
    A D U C a g sourceRightCap normalizedRightCap smoothD₃ hG.1 hGnot hmark.canonical
    L u R actualTail (retainedTail.take (turnTailCut - canonicalBody.length))
    beforeTail oldTail smoothHead smoothTail middle arcBefore commonArc arcAfter
    J hmark.maximal hmark.relator hmark.fractional hDword
    (show D.toWord <:+ L from ⟨previousPrefix, hPreviousPrefix⟩) hNextTail
    (by simpa only [originalTailPrefix] using hOriginalRetainedWord)
    hOutputRetainedWord hSmoothWord hSmoothingParts hCommonArcPosition hMarker hSquareMiddle
    (by simpa only [originalTailPrefix] using hRetainedPrefixClass) hMatchedEndCapClass hCrotation

private theorem raw_complement_period_bounds (m n : ℕ)
  (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
  (triangles :
    ℕ →
      FreeGroup (Fin m) →
        FreeGroup (Fin m) →
          FreeGroup (Fin m) ×
            FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
              FreeGroup (Fin m))
  (hprev : ∀ i ≤ r, RankConstructionHypotheses m n i triangles)
  (canonicalBody : List (Fin m × Bool)) (canonicalRoot : FreeGroup (Fin m)) (canonicalPower : ℕ)
  (hCanonicalRelator : canonicalRoot ^ n ∈ relators n (r + 1))
  (hCanonicalFraction :
    canonicalBody <+: (List.replicate canonicalPower canonicalRoot.toWord).flatten)
  (hCanonicalNonempty : canonicalRoot.toWord ≠ [])
  (hCanonicalRoot :
    IsPrimitive canonicalRoot ∧ FreeGroup.IsCyclicallyReduced canonicalRoot.toWord) :
  let rawCanonical := (canonicalRoot ^ n)⁻¹ * FreeGroup.mk canonicalBody;
  ∃ rawRoot rawPower,
    rawRoot ^ n ∈ relators n (r + 1) ∧
      rawRoot.toWord.length = canonicalRoot.toWord.length ∧
        rawCanonical.toWord <+: (List.replicate rawPower rawRoot.toWord).flatten := by
  classical
  intro rawCanonical
  by_cases hNegative : canonicalBody.length ≤ n * canonicalRoot.toWord.length
  · refine ⟨canonicalRoot⁻¹, n, ?_, ?_, ?_⟩
    · simpa only [inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega)
        (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
        (canonicalRoot ^ n) hCanonicalRelator
    · simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    · exact (complement_prefix_and_length canonicalRoot hCanonicalRoot.2 n canonicalBody
        canonicalPower hCanonicalFraction hNegative rawCanonical rfl).1
  · obtain ⟨rawPower, hperiod, _, _⟩ := positive_complement_word_prefix_and_deletion
      canonicalRoot hCanonicalRoot.2 hCanonicalNonempty n canonicalPower canonicalBody
      hCanonicalFraction (by omega) rawCanonical rfl
    exact ⟨canonicalRoot, rawPower, hCanonicalRelator, rfl, hperiod⟩

private theorem only_one_complement_fraction (m n r : ℕ)
    (canonicalLeft canonicalBody canonicalRight : List (Fin m × Bool))
    (canonicalRoot rawCanonical turnP turnLeftCap turnRightCap : FreeGroup (Fin m))
    (turnMiddle turnTail : List (Fin m × Bool))
  (hTurnCases :
    turnMiddle = [] ∨
      turnP.toWord = canonicalLeft ∧
          turnTail = canonicalRight ∧
            turnMiddle = rawCanonical.toWord ∧ n * canonicalRoot.toWord.length ≤
              canonicalBody.length ∨
        ∃ d₁ d₂ e₁ e₂,
          IsCanonicalTriangle n (r + 1 - 1) d₁ d₂ turnLeftCap ∧
            IsCanonicalTriangle n (r + 1 - 1) e₁ e₂ turnRightCap ∧
              canonicalLeft = turnP.toWord ++ d₁.toWord ∧
                canonicalRight = e₂.toWord ++ turnTail ∧
                  rawCanonical.toWord = d₂.toWord ++ turnMiddle ++ e₁.toWord ∧
                    canonicalBody.length ≤ n * canonicalRoot.toWord.length)
  :
  let turnTailCut := (canonicalBody ++ canonicalRight).length - turnTail.length;
  let ownTail := List.drop turnTailCut canonicalBody;
  turnMiddle = [] ∨ ownTail = [] := by
  classical
  intro turnTailCut ownTail
  have hOwnEmpty (hSmall : turnTail.length ≤ canonicalRight.length) : ownTail = [] := by
    apply List.length_eq_zero_iff.mp
    simp only [ownTail, List.length_drop, turnTailCut, List.length_append]
    omega
  rcases hTurnCases with hEmpty | hPositive | hNegative
  · exact Or.inl hEmpty
  · exact Or.inr (hOwnEmpty (by rw [hPositive.2.1]))
  · obtain ⟨d₁, d₂, e₁, e₂, _hD, _hE, _hLeft, hRight, _hRaw, _hLength⟩ := hNegative
    exact Or.inr (hOwnEmpty (by rw [hRight, List.length_append]; omega))

private theorem marker_free_smoothing_pieces (m n r : ℕ)
  (A : FreeGroup (Fin m)) (L u R : List (Fin m × Bool)) (a D C smoothD₁ smoothD₂ smoothD₃ :
    FreeGroup (Fin m))
  (middle : List (Fin m × Bool)) (hSmoothingTriangle : IsCanonicalTriangle n r smoothD₁ smoothD₂
    smoothD₃)
  (canonicalRoot rawCanonical turnP turnLeftCap turnRightCap : FreeGroup (Fin m))
  (hTurnLeftFree : IsPowerFreeModulo n r 15 turnLeftCap) (hTurnRightFree : IsPowerFreeModulo n r
    15 turnRightCap)
  (hTurnPrefixFree : IsPowerFreeModulo n r 15 turnP) (oldTail endTail beforeTail : List (Fin m ×
    Bool))
  (hNoFifteen :
    ∀ (F : FreeGroup (Fin m)),
      IsPowerFreeModulo n r 15 F →
        ∀ (b' : FreeGroup (Fin m)), b' ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
          b'.toWord).flatten <:+: F.toWord)
  (hEndNoFifteen :
    ∀ (b' : FreeGroup (Fin m)), b' ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b'.toWord).flatten <:+: endTail)
  (smoothHead arcBefore commonArc arcAfter : List (Fin m × Bool))
  (hSmoothingParts : middle = arcBefore ++ commonArc ++ arcAfter) (hCommonArc : commonArc <:+:
    oldTail)
  (hArcAfter : arcAfter <:+: endTail)
  (hCommonArcPosition :
    commonArc ≠ [] →
      smoothHead.length + arcBefore.length = max smoothHead.length beforeTail.length ∧
        smoothHead.length + arcBefore.length + commonArc.length =
          min (smoothHead.length + middle.length) (beforeTail.length + oldTail.length))
  (hCanonicalRawRetained : commonArc ≠ [] → rawCanonical.toWord.length < 153 *
    canonicalRoot.toWord.length)
  (hCommonArcInOriginal : commonArc <:+: D.toWord)
  (hActualPeriodArc : smoothD₃.toWord ++ arcBefore ++ commonArc ++ arcAfter ~r C.toWord)
  (hProtectedSourceArc :
    ∀ (g : FreeGroup (Fin m)),
      g ^ n ∈ relators n (r + 1) →
        (List.replicate 15 g.toWord).flatten <:+: commonArc →
          ∃ H before after T outputMiddle B',
            L = H ++ (List.replicate 15 g.toWord).flatten ++ before ∧
              R = after ++ (List.replicate 15 g.toWord).flatten ++ T ∧
                IsRankTurn n (r + 1) A B' ∧
                  B' = rankCanonicalForm n r (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u *
                    FreeGroup.mk R) ∧
                    B'.toWord =
                        H ++ (List.replicate 15 g.toWord).flatten ++ outputMiddle ++
                            (List.replicate 15 g.toWord).flatten ++
                          T ∧
                      (List.replicate 15 g.toWord).flatten ++ before ++ u ++ after ~r D.toWord ∧
                        (List.replicate 15 g.toWord).flatten ++ outputMiddle ~r C.toWord)
  (hMarker : ¬∃ g, g ^ n ∈ relators n (r + 1) ∧ (List.replicate 15 g.toWord).flatten <:+: commonArc)
  (hCommonFree :
    ∀ (g : FreeGroup (Fin m)), g ^ n ∈ relators n (r + 1) → ¬(List.replicate 15 g.toWord).flatten
      <:+: commonArc)
  (F : List (Fin m × Bool)) :
  F ∈ [smoothD₃.toWord, turnP.toWord, turnLeftCap.toWord, turnRightCap.toWord, commonArc,
    arcAfter] →
    ∀ (g : FreeGroup (Fin m)), g ^ n ∈ relators n (r + 1) → ¬(List.replicate 15 g.toWord).flatten
      <:+: F := by
  classical
  intro hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hNoFifteen smoothD₃ hSmoothingTriangle.free.2.2
  · exact hNoFifteen turnP hTurnPrefixFree
  · exact hNoFifteen turnLeftCap hTurnLeftFree
  · exact hNoFifteen turnRightCap hTurnRightFree
  · exact hCommonFree
  · intro g hg hIn
    exact hEndNoFifteen g hg (hIn.trans hArcAfter)

private theorem canonical_raw_retained_arc (m n : ℕ)
  (hbound : 491 ≤ n) (r : ℕ) (B A : FreeGroup (Fin m)) (X Y L u R : List (Fin m × Bool)) (N : ℕ)
    (a : FreeGroup (Fin m))
  (J : ℕ) (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J) (sourceLeftCap :
    FreeGroup (Fin m))
  (normalizedMiddle : List (Fin m × Bool)) (hSourceLeftFree : IsPowerFreeModulo n (r + 1 - 1) 15
    sourceLeftCap)
  (matchedTrace matchedRest : List (Fin m × Bool))
  (hMatchedSourceTrace : u = sourceLeftCap.toWord ++ matchedTrace ++ matchedRest) (canonicalBody :
    List (Fin m × Bool))
  (canonicalRoot : FreeGroup (Fin m)) (canonicalBefore canonicalAfter : List (Fin m × Bool))
  (hCanonicalBody : canonicalBody = canonicalBefore ++ matchedTrace ++ canonicalAfter)
  (hCanonicalPeriodLength : canonicalRoot.toWord.length = a.toWord.length)
  (hMatchedRightEndpoint :
    min (matchedTrace ++ matchedRest).length normalizedMiddle.length =
      min (matchedTrace ++ canonicalAfter).length normalizedMiddle.length)
  (rawCanonical : FreeGroup (Fin m))
  (hCanonicalRawBound :
    ∀ margin ≤ n,
      45 ≤ margin →
        (n - margin) * canonicalRoot.toWord.length < canonicalBody.length →
          rawCanonical.toWord.length < margin * canonicalRoot.toWord.length)
  (turnTailCut : ℕ)
  (hNoFifteen :
    ∀ (F : FreeGroup (Fin m)),
      IsPowerFreeModulo n r 15 F →
        ∀ (b' : FreeGroup (Fin m)), b' ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
          b'.toWord).flatten <:+: F.toWord)
  (commonArc : List (Fin m × Bool))
  (hCommonArc :
    commonArc <:+:
      List.drop (turnTailCut - canonicalBody.length) (List.drop (matchedTrace ++
        matchedRest).length normalizedMiddle))
  (hCommonNonempty : commonArc ≠ []) : rawCanonical.toWord.length < 153 *
    canonicalRoot.toWord.length := by
  classical
  let retainedTail := normalizedMiddle.drop (matchedTrace ++ matchedRest).length
  let oldTail := retainedTail.drop (turnTailCut - canonicalBody.length)
  have hTailNonempty : retainedTail ≠ [] := by
    intro hEmpty
    have hSub : commonArc <:+: oldTail := hCommonArc
    have hOldEmpty : oldTail = [] := by simp only [oldTail, hEmpty, List.drop_nil]
    rw [hOldEmpty] at hSub
    exact hCommonNonempty (List.infix_nil.mp hSub)
  have hOriginalBefore : (matchedTrace ++ matchedRest).length < normalizedMiddle.length := by
    apply lt_of_not_ge
    intro h
    exact hTailNonempty (List.drop_eq_nil_iff.mpr h)
  have hClamped : min (matchedTrace ++ canonicalAfter).length normalizedMiddle.length =
      (matchedTrace ++ matchedRest).length :=
    hMatchedRightEndpoint.symm.trans (Nat.min_eq_left hOriginalBefore.le)
  have hCanonicalBefore : (matchedTrace ++ canonicalAfter).length < normalizedMiddle.length := by
    have hMin : min (matchedTrace ++ canonicalAfter).length normalizedMiddle.length <
        normalizedMiddle.length := hClamped.trans_lt hOriginalBefore
    exact (min_lt_iff.mp hMin).resolve_right (lt_irrefl _)
  have hMatchedLength : (matchedTrace ++ canonicalAfter).length =
      (matchedTrace ++ matchedRest).length :=
    (Nat.min_eq_left hCanonicalBefore.le).symm.trans hClamped
  have hSourceCapShort : sourceLeftCap.toWord.length < 15 * a.toWord.length := by
    apply lt_of_not_ge
    intro hLong
    have hCapPrefix : sourceLeftCap.toWord <+: u :=
      ⟨matchedTrace ++ matchedRest, by simpa only [List.append_assoc] using
          hMatchedSourceTrace.symm⟩
    have hGuard : (List.replicate 15 a.toWord).flatten <+: sourceLeftCap.toWord :=
      List.prefix_of_prefix_length_le
        (flatten_replicate_prefix a.toWord (le_max_left 15 J))
        (hCapPrefix.trans (hmark.fractional.trans
          (flatten_replicate_prefix a.toWord (le_max_right 15 J))))
        (by simpa only [PowerRemainder.length_flatten_replicate] using hLong)
    exact hNoFifteen sourceLeftCap
      (by simpa only [Nat.add_sub_cancel] using hSourceLeftFree) a hmark.relator hGuard.isInfix
  have hSourceLength : u.length = sourceLeftCap.toWord.length + (matchedTrace ++
      matchedRest).length := by
    simpa only [List.length_append, Nat.add_assoc] using congrArg List.length hMatchedSourceTrace
  have hCanonicalLength : canonicalBody.length =
      canonicalBefore.length + (matchedTrace ++ canonicalAfter).length := by
    simpa only [List.length_append, Nat.add_assoc] using congrArg List.length hCanonicalBody
  have hLoss : u.length < canonicalBody.length + 15 * a.toWord.length := by
    have hRetainedLength : (matchedTrace ++ matchedRest).length ≤ canonicalBody.length := by
      rw [← hMatchedLength, hCanonicalLength]
      exact Nat.le_add_left _ _
    calc
      u.length = sourceLeftCap.toWord.length + (matchedTrace ++ matchedRest).length :=
          hSourceLength
      _ < 15 * a.toWord.length + (matchedTrace ++ matchedRest).length :=
        Nat.add_lt_add_right hSourceCapShort _
      _ = (matchedTrace ++ matchedRest).length + 15 * a.toWord.length := Nat.add_comm _ _
      _ ≤ canonicalBody.length + 15 * a.toWord.length := Nat.add_le_add_right hRetainedLength _
  have hn138 : 138 ≤ n := (Nat.le_add_right 138 353).trans hbound
  have hn153 : 153 ≤ n := (Nat.le_add_right 153 338).trans hbound
  have hSourceLarge : (n - 138) * a.toWord.length < u.length := by
    apply (Nat.cast_lt (α := ℚ)).mp
    rw [Nat.cast_mul, Nat.cast_sub hn138]
    exact hmark.large
  have hShift : (n - 153) + 15 = n - 138 := by
    have hSub : n - 153 = n - 138 - 15 := (Nat.sub_sub n 138 15).symm
    rw [hSub, Nat.sub_add_cancel ((Nat.le_sub_iff_add_le hn138).mpr hn153)]
  have hLower : (n - 153) * canonicalRoot.toWord.length < canonicalBody.length := by
    rw [hCanonicalPeriodLength]
    have hShifted : (n - 153) * a.toWord.length + 15 * a.toWord.length <
        canonicalBody.length + 15 * a.toWord.length := by
      rw [← Nat.add_mul (n - 153) 15, hShift]
      exact hSourceLarge.trans hLoss
    exact Nat.lt_of_add_lt_add_right hShifted
  exact hCanonicalRawBound 153 hn153 (Nat.le_add_right 45 108) hLower

private theorem canonical_raw_margin_bound (m n : ℕ)
  (canonicalBody : List (Fin m × Bool)) (canonicalRoot : FreeGroup (Fin m)) (canonicalPower : ℕ)
  (hCanonicalFraction : canonicalBody <+: (List.replicate canonicalPower
    canonicalRoot.toWord).flatten)
  (hCanonicalNonempty : canonicalRoot.toWord ≠ [])
  (hCanonicalUpper : canonicalBody.length < (n + 45) * canonicalRoot.toWord.length)
  (hCanonicalRoot : IsPrimitive canonicalRoot ∧ FreeGroup.IsCyclicallyReduced
    canonicalRoot.toWord) (margin : ℕ)
  (hMargin : margin ≤ n) (hPositiveMargin : 45 ≤ margin)
  (hLower : (n - margin) * canonicalRoot.toWord.length < canonicalBody.length) :
  let rawCanonical := (canonicalRoot ^ n)⁻¹ * FreeGroup.mk canonicalBody;
  rawCanonical.toWord.length < margin * canonicalRoot.toWord.length := by
  classical
  let rawCanonical := (canonicalRoot ^ n)⁻¹ * FreeGroup.mk canonicalBody
  by_cases hNegative : canonicalBody.length ≤ n * canonicalRoot.toWord.length
  · have hLength := (complement_prefix_and_length canonicalRoot hCanonicalRoot.2 n canonicalBody
      canonicalPower hCanonicalFraction hNegative rawCanonical rfl).2
    have hSplit : (n - margin) * canonicalRoot.toWord.length + margin *
        canonicalRoot.toWord.length =
        n * canonicalRoot.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hMargin]
    exact Nat.lt_of_add_lt_add_left
      (hLength.trans_lt (hSplit.symm.trans_lt (Nat.add_lt_add_right hLower _)))
  · obtain ⟨_, _, hDelete, _⟩ := positive_complement_word_prefix_and_deletion canonicalRoot
      hCanonicalRoot.2 hCanonicalNonempty n canonicalPower canonicalBody hCanonicalFraction
      (le_of_lt (lt_of_not_ge hNegative)) rawCanonical rfl
    have hLength := congrArg List.length hDelete
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLength
    have hUpper := hCanonicalUpper.trans_le (Nat.mul_le_mul_right _
      (Nat.add_le_add_left hPositiveMargin n))
    rw [Nat.add_mul, hLength] at hUpper
    exact Nat.lt_of_add_lt_add_left hUpper

private theorem smoothing_start_before_tail {α : Type*}
    (word smoothHead middle smoothTail beforeTail oldTail endTail guard : List α)
    (hSmoothWord : word = smoothHead ++ middle ++ smoothTail)
    (hBeforeTailWord : word = beforeTail ++ oldTail ++ endTail)
    (hProtected : guard <:+: middle) (hEndNoGuard : ¬guard <:+: endTail) :
    smoothHead.length < beforeTail.length + oldTail.length := by
  have hSmoothTotal := congrArg List.length hSmoothWord
  have hOutputTotal := congrArg List.length hBeforeTailWord
  simp only [List.length_append] at hSmoothTotal hOutputTotal
  by_contra hAfter
  have hInside : middle <:+: endTail := isInfix_of_literal_interval_containment word
    smoothHead middle smoothTail (beforeTail ++ oldTail) endTail [] hSmoothWord
    (by simpa only [List.append_nil, List.append_assoc] using hBeforeTailWord)
    (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega)
  exact hEndNoGuard (hProtected.trans hInside)

private theorem select_smoothing_arc {α : Type*}
    (word smoothHead middle smoothTail beforeTail oldTail endTail : List α)
    (hSmoothWord : word = smoothHead ++ middle ++ smoothTail)
    (hBeforeTailWord : word = beforeTail ++ oldTail ++ endTail)
    (hSmoothStart : smoothHead.length < beforeTail.length + oldTail.length) :
    ∃ arcBefore commonArc arcAfter,
      middle = arcBefore ++ commonArc ++ arcAfter ∧
      arcBefore <:+: beforeTail ∧ commonArc <:+: oldTail ∧ arcAfter <:+: endTail ∧
      (commonArc ≠ [] →
        smoothHead.length + arcBefore.length = max smoothHead.length beforeTail.length ∧
        smoothHead.length + arcBefore.length + commonArc.length =
          min (smoothHead.length + middle.length) (beforeTail.length + oldTail.length)) := by
  by_cases hMeet : beforeTail.length ≤ smoothHead.length + middle.length
  · obtain ⟨arcBefore, commonArc, arcAfter, hParts, hBefore, hCommon, hAfter, hStart, hEnd⟩ :=
      exists_positioned_three_intersection word smoothHead middle smoothTail beforeTail oldTail
        endTail hSmoothWord hBeforeTailWord hMeet hSmoothStart.le
    exact ⟨arcBefore, commonArc, arcAfter, hParts, hBefore, hCommon, hAfter,
      fun _ => ⟨hStart, hEnd⟩⟩
  · have hInside : middle <:+: beforeTail := isInfix_of_literal_interval_containment word
      smoothHead middle smoothTail [] beforeTail (oldTail ++ endTail) hSmoothWord
      (by simpa only [List.nil_append, List.append_assoc] using hBeforeTailWord)
      (by simp only [List.length_nil]; omega) (by
        simp only [List.length_nil, Nat.zero_add]
        omega)
    exact ⟨middle, [], [], by simp only [List.append_nil], hInside, List.nil_infix,
      List.nil_infix, fun h => False.elim (h rfl)⟩

private theorem normalized_relator_class (m n r : ℕ)
  (a sourceLeftCap normalizedLeftCap : FreeGroup (Fin m))
  (hLeftCapClass :
    (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 - 1), relators n i)))
      sourceLeftCap =
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 - 1), relators n i)))
        normalizedLeftCap)
  (matchedRoot : FreeGroup (Fin m))
  (hOriginalPhase : sourceLeftCap * matchedRoot ^ n * sourceLeftCap⁻¹ = a ^ n) :
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r), relators n i));
  f (FreeGroup.mk normalizedLeftCap.toWord * matchedRoot ^ n * (FreeGroup.mk
    normalizedLeftCap.toWord)⁻¹) = f (a ^ n) := by
  classical
  intro f
  have hCapClass : f sourceLeftCap = f normalizedLeftCap := by
    have h := hLeftCapClass
    rw [show r + 1 - 1 = r by omega] at h
    exact h
  simp only [FreeGroup.mk_toWord, map_mul, map_inv]
  rw [← hCapClass]
  simpa only [map_mul, map_inv] using congrArg f hOriginalPhase

private theorem original_final_cap_is_power_free (m n r : ℕ)
  (sourceRightCap : FreeGroup (Fin m)) (normalizedMiddle : List (Fin m × Bool))
  (hSourceRightFree : IsPowerFreeModulo n (r + 1 - 1) 15 sourceRightCap)
  (matchedTrace matchedRest : List (Fin m × Bool)) (originalEndCap : FreeGroup (Fin m))
  (hOriginalEndCapWord :
    originalEndCap.toWord =
      List.drop ((matchedTrace ++ matchedRest).length - normalizedMiddle.length)
        sourceRightCap.toWord) :
  IsPowerFreeModulo n r 15 originalEndCap := by
  classical
  apply (show IsPowerFreeModulo n r 15 sourceRightCap from by
    simpa only [Nat.add_sub_cancel] using hSourceRightFree).of_infix
  rw [hOriginalEndCapWord]
  exact (List.drop_suffix _ _).isInfix

private theorem canonical_body_large_measure (m n r : ℕ)
  (B A : FreeGroup (Fin m)) (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J :
    ℕ)
  (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J) (canonicalBody : List (Fin m
    × Bool))
  (canonicalRoot : FreeGroup (Fin m)) (hCanonicalPeriodLength : canonicalRoot.toWord.length =
    a.toWord.length)
  (hCanonicalRetained : u.length < canonicalBody.length + 30 * a.toWord.length) :
  ((n : ℚ) - 168) * canonicalRoot.toWord.length < (canonicalBody.length : ℚ) := by
  classical
  rw [hCanonicalPeriodLength]
  have hLoss : (u.length : ℚ) < (canonicalBody.length : ℚ) + 30 * a.toWord.length := by
    exact_mod_cast hCanonicalRetained
  have hLarge := hmark.large
  linarith only [hLoss, hLarge]

private theorem canonical_body_lower_length (m n : ℕ) (hbound : 491 ≤ n)
    (canonicalBody : List (Fin m × Bool)) (canonicalRoot : FreeGroup (Fin m))
  (hCanonicalLarge : ((n : ℚ) - 168) * canonicalRoot.toWord.length < (canonicalBody.length : ℚ)) :
  (n - 168) * canonicalRoot.toWord.length < canonicalBody.length := by
  classical
  have hCast : ((n - 168 : ℕ) : ℚ) = (n : ℚ) - 168 := by
    rw [Nat.cast_sub (by omega : 168 ≤ n)]
    norm_num
  exact_mod_cast (by simpa only [Nat.cast_mul, hCast] using hCanonicalLarge :
    (((n - 168) * canonicalRoot.toWord.length : ℕ) : ℚ) < canonicalBody.length)

section PairedCost

variable
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ →
      FreeGroup (Fin m) →
        FreeGroup (Fin m) →
          FreeGroup (Fin m) ×
            FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m))
    (hprev : ∀ i ≤ r, RankConstructionHypotheses m n i triangles) (B A : FreeGroup (Fin m))
    (X Y L u R : List (Fin m × Bool))
    (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ)
    (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J)
    (D U : FreeGroup (Fin m))

section Smoothing

variable
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D))
    (C : FreeGroup (Fin m))
    (hC : IsCyclicallyCanonical n r C) (actualTail : List (Fin m × Bool))
    (hDword : D.toWord = u ++ actualTail)
    (hNextTail : actualTail <+: R)
    (hOldMark : (([], u, actualTail), a) ∈
          (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
            (by omega) D 47 (by norm_num)).toFinset)
    (hSourceRemoved : (n : ℚ) - 138 < (u.length : ℚ) / a.toWord.length)
    (smoothD₁ smoothD₂ smoothD₃ : FreeGroup (Fin m))
    (middle : List (Fin m × Bool)) (hCrotation : smoothD₃.toWord ++ middle ~r C.toWord)
    (hSamePowerFamily : ∀ (M : ℕ),
      (rankCanonicalForm n r (U ^ (M + 1))).toWord =
        FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord ++ middle ++
              (List.replicate M (smoothD₃.toWord ++ middle)).flatten ++
            smoothD₁.toWord ++
          FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord))
    (hSmoothingTriangle : IsCanonicalTriangle n r smoothD₁ smoothD₂ smoothD₃)
    (hRawUpper : u.length < (n + 15) * a.toWord.length)
    (previousPrefix : List (Fin m × Bool)) (hPreviousPrefix : previousPrefix ++ D.toWord = L)

include m n hm hn hbound r hr triangles hprev B A X Y L u R N a J hmark D U hU C hC actualTail
    hDword hNextTail hOldMark
    hSourceRemoved smoothD₁ smoothD₂ smoothD₃ middle hCrotation hSamePowerFamily hSmoothingTriangle
    hRawUpper previousPrefix hPreviousPrefix in
private theorem paired_cut_cost_of_protected_arc
    (sourceRightCap normalizedRightCap : FreeGroup (Fin m))
    (normalizedMiddle : List (Fin m × Bool))
    (hRightCapClass : (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 - 1),
      relators n i)) :
          FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 -
      1), relators n i))
        sourceRightCap =
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 - 1), relators n i)) :
          FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 -
      1), relators n i))
        normalizedRightCap)
    (matchedTrace matchedRest canonicalLeft canonicalBody canonicalRight : List (Fin m × Bool))
    (canonicalRoot : FreeGroup (Fin m))
    (canonicalPower : ℕ) (hCanonicalRelator : canonicalRoot ^ n ∈ relators n (r + 1))
    (hCanonicalFraction : canonicalBody <+: (List.replicate canonicalPower
      canonicalRoot.toWord).flatten)
    (canonicalAfter : List (Fin m × Bool)) (hCanonicalNonempty : canonicalRoot.toWord ≠ [])
    (hMatchedRightEndpoint : min (matchedTrace ++ matchedRest).length normalizedMiddle.length =
      min (matchedTrace ++ canonicalAfter).length normalizedMiddle.length) :
    let retainedTail := List.drop (matchedTrace ++ matchedRest).length normalizedMiddle
    let originalEndCap := FreeGroup.mk (List.drop ((matchedTrace ++ matchedRest).length -
      normalizedMiddle.length) sourceRightCap.toWord)
    let canonicalEndCap := FreeGroup.mk (List.drop ((matchedTrace ++ canonicalAfter).length -
      normalizedMiddle.length) normalizedRightCap.toWord)
    ∀ (_ : originalEndCap.toWord = List.drop ((matchedTrace ++ matchedRest).length -
      normalizedMiddle.length) sourceRightCap.toWord),
    ∀ (_ : canonicalEndCap.toWord =
      List.drop ((matchedTrace ++ canonicalAfter).length - normalizedMiddle.length)
      normalizedRightCap.toWord),
    ∀ (_ : actualTail = retainedTail ++ originalEndCap.toWord),
    ∀ (_ : (n - 168) * canonicalRoot.toWord.length < canonicalBody.length),
    ∀ (_ : IsPrimitive canonicalRoot ∧ FreeGroup.IsCyclicallyReduced canonicalRoot.toWord),
    let rawCanonical := (canonicalRoot ^ n)⁻¹ * FreeGroup.mk canonicalBody
    ∀ (_ : rawCanonical.toWord.length < 168 * canonicalRoot.toWord.length),
    ∀ (ownCount : ℕ),
    ∀ (ownRemainder : List (Fin m × Bool)),
    ∀ (_ : canonicalBody.length = ownCount * canonicalRoot.toWord.length + ownRemainder.length),
    ∀ (turnP : FreeGroup (Fin m)),
    ∀ (turnLeftCap : FreeGroup (Fin m)),
    ∀ (turnRightCap : FreeGroup (Fin m)),
    ∀ (turnMiddle : List (Fin m × Bool)),
    ∀ (turnTail : List (Fin m × Bool)),
    ∀ (_ : IsPowerFreeModulo n r 15 turnLeftCap),
    ∀ (_ : IsPowerFreeModulo n r 15 turnRightCap),
    ∀ (_ : turnMiddle <:+: rawCanonical.toWord),
    ∀ (_ : turnMiddle = [] ∨
      turnP.toWord = canonicalLeft ∧
          turnTail = canonicalRight ∧
            turnMiddle = rawCanonical.toWord ∧ n * canonicalRoot.toWord.length ≤
      canonicalBody.length ∨
        ∃ d₁ d₂ e₁ e₂,
          IsCanonicalTriangle n (r + 1 - 1) d₁ d₂ turnLeftCap ∧
            IsCanonicalTriangle n (r + 1 - 1) e₁ e₂ turnRightCap ∧
              canonicalLeft = turnP.toWord ++ d₁.toWord ∧
                canonicalRight = e₂.toWord ++ turnTail ∧
                  rawCanonical.toWord = d₂.toWord ++ turnMiddle ++ e₁.toWord ∧
                    canonicalBody.length ≤ n * canonicalRoot.toWord.length),
    ∀ (_ : IsPowerFreeModulo n r 15 turnP),
    let turnTailCut := (canonicalBody ++ canonicalRight).length - turnTail.length
    let ownTail := List.drop turnTailCut canonicalBody
    let oldTail := List.drop (turnTailCut - canonicalBody.length) retainedTail
    let endTail := List.drop (turnTailCut - (canonicalBody.length + retainedTail.length))
      canonicalEndCap.toWord
    ∀ (_ : ownTail.length < 30 * canonicalRoot.toWord.length),
    ∀ (_ : ownTail <:+: (List.replicate canonicalPower canonicalRoot.toWord).flatten),
    let beforeTail := turnP.toWord ++ turnLeftCap.toWord ++ turnMiddle ++ turnRightCap.toWord ++
      ownTail
    ∀ (_ : U.toWord = beforeTail ++ oldTail ++ endTail),
    ∀ (_ : ∀ (F : FreeGroup (Fin m)),
      IsPowerFreeModulo n r 15 F →
        ∀ (b' : FreeGroup (Fin m)), b' ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b'.toWord).flatten <:+: F.toWord),
    ∀ (_ : ∀ (b' : FreeGroup (Fin m)), b' ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b'.toWord).flatten <:+: endTail),
    let smoothHead := FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord
    let smoothTail := smoothD₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator
      U.toWord)
    ∀ (_ : U.toWord = smoothHead ++ middle ++ smoothTail),
    ∀ (arcBefore : List (Fin m × Bool)),
    ∀ (commonArc : List (Fin m × Bool)),
    ∀ (arcAfter : List (Fin m × Bool)),
    ∀ (_ : middle = arcBefore ++ commonArc ++ arcAfter),
    ∀ (_ : arcBefore <:+: beforeTail),
    ∀ (_ : commonArc <:+: oldTail),
    ∀ (_ : arcAfter <:+: endTail),
    ∀ (_ : commonArc ≠ [] →
      smoothHead.length + arcBefore.length = max smoothHead.length beforeTail.length ∧
        smoothHead.length + arcBefore.length + commonArc.length =
          min (smoothHead.length + middle.length) (beforeTail.length + oldTail.length)),
    ∀ (_ : commonArc ≠ [] → rawCanonical.toWord.length < 153 * canonicalRoot.toWord.length),
    ∀ (_ : commonArc <:+: D.toWord),
    ∀ (_ : smoothD₃.toWord ++ arcBefore ++ commonArc ++ arcAfter ~r C.toWord),
    ∀ k : ℕ, ∃ j : ℕ,
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) + ((n : ℚ) - 490) ≤
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) := by
  classical
  intro retainedTail originalEndCap canonicalEndCap hOriginalEndCapWord hCanonicalEndCapWord
    hOriginalTailExact hCanonicalLower hCanonicalRoot rawCanonical hCanonicalRaw ownCount
    ownRemainder hOwnLength turnP turnLeftCap turnRightCap turnMiddle turnTail hTurnLeftFree
    hTurnRightFree hTurnMiddleInRaw hTurnCases hTurnPrefixFree turnTailCut ownTail oldTail
    endTail hOwnTailShort hOwnTailInFraction beforeTail hBeforeTailWord hNoFifteen hEndNoFifteen
    smoothHead smoothTail hSmoothWord arcBefore commonArc arcAfter hSmoothingParts hArcBefore
    hCommonArc hArcAfter hCommonArcPosition hCanonicalRawRetained hCommonArcInOriginal
    hActualPeriodArc
  let old := (hprev r le_rfl).toRankCoreHypotheses
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hProtectedSourceArc (g : FreeGroup (Fin m)) (hg : g ^ n ∈ relators n (r + 1))
      (hMarker : (List.replicate 15 g.toWord).flatten <:+: commonArc) :
      ∃ H before after T outputMiddle : List (Fin m × Bool), ∃ B' : FreeGroup (Fin m),
        L = H ++ (List.replicate 15 g.toWord).flatten ++ before ∧
        R = after ++ (List.replicate 15 g.toWord).flatten ++ T ∧
        IsRankTurn n (r + 1) A B' ∧
        B' = rankCanonicalForm n r (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) ∧
        B'.toWord = H ++ (List.replicate 15 g.toWord).flatten ++ outputMiddle ++
          (List.replicate 15 g.toWord).flatten ++ T ∧
        List.IsRotated ((List.replicate 15 g.toWord).flatten ++ before ++ u ++ after) D.toWord ∧
        List.IsRotated ((List.replicate 15 g.toWord).flatten ++ outputMiddle) C.toWord := by
    exact protected_source_arc_contains_guard m n hbound r hr triangles B A X Y L u R N a J
      hmark D U hU C actualTail hDword hNextTail smoothD₁ smoothD₂ smoothD₃ middle hCrotation
      hSamePowerFamily previousPrefix hPreviousPrefix sourceRightCap normalizedRightCap
      normalizedMiddle hRightCapClass matchedTrace matchedRest canonicalBody canonicalAfter
      hMatchedRightEndpoint originalEndCap canonicalEndCap hOriginalEndCapWord
      hCanonicalEndCapWord hOriginalTailExact
      turnTailCut beforeTail hBeforeTailWord hSmoothWord arcBefore commonArc arcAfter
      hSmoothingParts hCommonArc hCommonArcPosition old g hg hMarker
  have hRawPeriod : ∃ rawRoot : FreeGroup (Fin m), ∃ rawPower : ℕ,
      rawRoot ^ n ∈ relators n (r + 1) ∧ rawRoot.toWord.length = canonicalRoot.toWord.length ∧
        rawCanonical.toWord <+: (List.replicate rawPower rawRoot.toWord).flatten := by
    exact raw_complement_period_bounds m n hbound r hr triangles hprev canonicalBody canonicalRoot
      canonicalPower hCanonicalRelator hCanonicalFraction hCanonicalNonempty hCanonicalRoot
  obtain ⟨rawRoot, rawPower, hRawRelator, hRawRootLength, hRawFraction⟩ := hRawPeriod
  have hOnlyOneFraction : turnMiddle = [] ∨ ownTail = [] := by
    exact only_one_complement_fraction m n r canonicalLeft canonicalBody canonicalRight
      canonicalRoot rawCanonical turnP turnLeftCap turnRightCap turnMiddle turnTail hTurnCases
  by_cases hMarker : ∃ g : FreeGroup (Fin m),
      g ^ n ∈ relators n (r + 1) ∧ (List.replicate 15 g.toWord).flatten <:+: commonArc
  · obtain ⟨g, hg, hGuard⟩ := hMarker
    obtain ⟨H, before, after, T, outputMiddle, B', hLeftGuard, hRightGuard, hTurn,
      hTurnValue, hOutputGuards, hSourcePeriod, hTargetPeriod⟩ := hProtectedSourceArc g hg hGuard
    have hG := root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) g hg
    have hGnot : g ^ n ∉ (⋃ i ≤ r, relators n i) := by
      simpa only [Nat.add_sub_cancel] using
        relator_not_mem_earlier_of_definition n (r + 1) (by omega) (by omega) (g ^ n) hg
    have hguarded := guarded_original_short_turn_period_cut_cost m n hm hn hbound r
      (fun i hi => (hprev i hi).toRankCoreHypotheses)
      A B' D C a g hG.1 hGnot hmark.canonical L u R J hmark.maximal hmark.relator
      hmark.fractional hmark.large hRawUpper H before after T outputMiddle
      hLeftGuard hRightGuard hTurnValue hOutputGuards hSourcePeriod hTargetPeriod
          hC.cyclicallyReduced
    intro cut
    obtain ⟨j, hj⟩ := hguarded cut
    exact ⟨j, hj⟩
  · classical
    have hCommonFree (g : FreeGroup (Fin m)) (hg : g ^ n ∈ relators n (r + 1)) :
        ¬(List.replicate 15 g.toWord).flatten <:+: commonArc := by
      intro hIn
      exact hMarker ⟨g, hg, hIn⟩
    have hFreePieces :
        ∀ F ∈ [smoothD₃.toWord, turnP.toWord, turnLeftCap.toWord, turnRightCap.toWord, commonArc,
            arcAfter],
          ∀ g : FreeGroup (Fin m), g ^ n ∈ relators n (r + 1) →
            ¬(List.replicate 15 g.toWord).flatten <:+: F := by
      exact marker_free_smoothing_pieces m n r A L u R a D C smoothD₁ smoothD₂ smoothD₃ middle
        hSmoothingTriangle canonicalRoot rawCanonical turnP turnLeftCap turnRightCap
        hTurnLeftFree hTurnRightFree hTurnPrefixFree oldTail endTail beforeTail hNoFifteen
        hEndNoFifteen smoothHead arcBefore commonArc arcAfter hSmoothingParts hCommonArc
        hArcAfter hCommonArcPosition hCanonicalRawRetained hCommonArcInOriginal hActualPeriodArc
        hProtectedSourceArc hMarker hCommonFree
    have hpackets := exists_short_complement_zero_credit_budget_of_marker_free_arc m n hm hn hbound
      (r + 1) (by omega) (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
      D C a u actualTail hC.cyclicallyReduced hOldMark hSourceRemoved.le
      smoothD₃.toWord turnP.toWord turnLeftCap.toWord turnMiddle turnRightCap.toWord ownTail
      arcBefore commonArc arcAfter
      (by simpa only [beforeTail, List.append_assoc] using hArcBefore)
      hActualPeriodArc hFreePieces rawRoot canonicalRoot hRawRelator hCanonicalRelator rawPower
          canonicalPower
      (hTurnMiddleInRaw.trans hRawFraction.isInfix) hOwnTailInFraction
      (by rw [hRawRootLength]; exact hTurnMiddleInRaw.length_le.trans_lt hCanonicalRaw)
      (fun h => by
        rw [hRawRootLength]
        exact hTurnMiddleInRaw.length_le.trans_lt (hCanonicalRawRetained h))
      hOwnTailShort hOnlyOneFraction
    intro targetCut
    obtain ⟨j, credit, birth, loss, hbudget, _hbirth, _hloss, _hcredit, _htraces⟩ := hpackets
        targetCut
    refine ⟨j, ?_⟩
    have hcost := hbudget.cost_le
    have hconstant : (n : ℚ) - 138 - 352 = (n : ℚ) - 490 := by
      rw [sub_sub, (show (138 : ℚ) + 352 = 490 from (Nat.cast_add 138 352).symm)]
    exact hconstant ▸ hcost

include m n hm hn hbound r hr triangles hprev B A X Y L u R N a J hmark D U hU C hC actualTail
    hDword hNextTail hOldMark
    hSourceRemoved smoothD₁ smoothD₂ smoothD₃ middle hCrotation hSamePowerFamily hSmoothingTriangle
    hRawUpper previousPrefix hPreviousPrefix in
private theorem paired_cut_cost_of_smoothing_arcs
    (sourceLeftCap sourceRightCap normalizedRightCap : FreeGroup (Fin m))
    (normalizedMiddle : List (Fin m × Bool))
    (hSourceLeftFree : IsPowerFreeModulo n (r + 1 - 1) 15 sourceLeftCap)
    (hRightCapClass : (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 - 1),
      relators n i)) :
          FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 -
      1), relators n i))
        sourceRightCap =
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 - 1), relators n i)) :
          FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 -
      1), relators n i))
        normalizedRightCap)
    (matchedTrace matchedRest : List (Fin m × Bool))
    (hMatchedSourceTrace : u = sourceLeftCap.toWord ++ matchedTrace ++ matchedRest)
    (canonicalLeft canonicalBody canonicalRight : List (Fin m × Bool))
    (canonicalRoot : FreeGroup (Fin m)) (canonicalPower : ℕ)
    (hCanonicalRelator : canonicalRoot ^ n ∈ relators n (r + 1))
    (hCanonicalFraction : canonicalBody <+: (List.replicate canonicalPower
      canonicalRoot.toWord).flatten)
    (canonicalBefore canonicalAfter : List (Fin m × Bool))
    (hCanonicalBody : canonicalBody = canonicalBefore ++ matchedTrace ++ canonicalAfter)
    (hCanonicalPeriodLength : canonicalRoot.toWord.length = a.toWord.length)
    (hCanonicalNonempty : canonicalRoot.toWord ≠ [])
    (hMatchedRightEndpoint : min (matchedTrace ++ matchedRest).length normalizedMiddle.length =
      min (matchedTrace ++ canonicalAfter).length normalizedMiddle.length) :
    let retainedTail := List.drop (matchedTrace ++ matchedRest).length normalizedMiddle
    let originalEndCap := FreeGroup.mk (List.drop ((matchedTrace ++ matchedRest).length -
      normalizedMiddle.length) sourceRightCap.toWord)
    let canonicalEndCap := FreeGroup.mk (List.drop ((matchedTrace ++ canonicalAfter).length -
      normalizedMiddle.length) normalizedRightCap.toWord)
    ∀ (_ : originalEndCap.toWord = List.drop ((matchedTrace ++ matchedRest).length -
      normalizedMiddle.length) sourceRightCap.toWord),
    ∀ (_ : canonicalEndCap.toWord =
      List.drop ((matchedTrace ++ canonicalAfter).length - normalizedMiddle.length)
      normalizedRightCap.toWord),
    ∀ (_ : actualTail = retainedTail ++ originalEndCap.toWord),
    ∀ (_ : (n - 168) * canonicalRoot.toWord.length < canonicalBody.length),
    ∀ (_ : IsPrimitive canonicalRoot ∧ FreeGroup.IsCyclicallyReduced canonicalRoot.toWord),
    let rawCanonical := (canonicalRoot ^ n)⁻¹ * FreeGroup.mk canonicalBody
    ∀ (_ : ∀ margin ≤ n,
      45 ≤ margin →
        (n - margin) * canonicalRoot.toWord.length < canonicalBody.length →
          rawCanonical.toWord.length < margin * canonicalRoot.toWord.length),
    ∀ (_ : rawCanonical.toWord.length < 168 * canonicalRoot.toWord.length),
    ∀ (ownCount : ℕ),
    ∀ (ownRemainder : List (Fin m × Bool)),
    ∀ (_ : canonicalBody.length = ownCount * canonicalRoot.toWord.length + ownRemainder.length),
    ∀ (turnP : FreeGroup (Fin m)),
    ∀ (turnLeftCap : FreeGroup (Fin m)),
    ∀ (turnRightCap : FreeGroup (Fin m)),
    ∀ (turnMiddle : List (Fin m × Bool)),
    ∀ (turnTail : List (Fin m × Bool)),
    ∀ (_ : IsPowerFreeModulo n r 15 turnLeftCap),
    ∀ (_ : IsPowerFreeModulo n r 15 turnRightCap),
    ∀ (_ : turnMiddle <:+: rawCanonical.toWord),
    ∀ (_ : turnMiddle = [] ∨
      turnP.toWord = canonicalLeft ∧
          turnTail = canonicalRight ∧
            turnMiddle = rawCanonical.toWord ∧ n * canonicalRoot.toWord.length ≤
      canonicalBody.length ∨
        ∃ d₁ d₂ e₁ e₂,
          IsCanonicalTriangle n (r + 1 - 1) d₁ d₂ turnLeftCap ∧
            IsCanonicalTriangle n (r + 1 - 1) e₁ e₂ turnRightCap ∧
              canonicalLeft = turnP.toWord ++ d₁.toWord ∧
                canonicalRight = e₂.toWord ++ turnTail ∧
                  rawCanonical.toWord = d₂.toWord ++ turnMiddle ++ e₁.toWord ∧
                    canonicalBody.length ≤ n * canonicalRoot.toWord.length),
    ∀ (_ : IsPowerFreeModulo n r 15 turnP),
    let turnTailCut := (canonicalBody ++ canonicalRight).length - turnTail.length
    let ownTail := List.drop turnTailCut canonicalBody
    let oldTail := List.drop (turnTailCut - canonicalBody.length) retainedTail
    let endTail := List.drop (turnTailCut - (canonicalBody.length + retainedTail.length))
      canonicalEndCap.toWord
    ∀ (_ : ownTail.length < 30 * canonicalRoot.toWord.length),
    ∀ (_ : ownTail <:+: (List.replicate canonicalPower canonicalRoot.toWord).flatten),
    ∀ (_ : oldTail <:+: actualTail),
    let beforeTail := turnP.toWord ++ turnLeftCap.toWord ++ turnMiddle ++ turnRightCap.toWord ++
      ownTail
    ∀ (_ : U.toWord = beforeTail ++ oldTail ++ endTail),
    ∀ (_ : ∀ (F : FreeGroup (Fin m)),
      IsPowerFreeModulo n r 15 F →
        ∀ (b' : FreeGroup (Fin m)), b' ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b'.toWord).flatten <:+: F.toWord),
    ∀ (_ : ∀ (b' : FreeGroup (Fin m)), b' ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b'.toWord).flatten <:+: endTail),
    let smoothHead := FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord
    let smoothTail := smoothD₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator
      U.toWord)
    ∀ (_ : U.toWord = smoothHead ++ middle ++ smoothTail),
    ∀ (arcBefore : List (Fin m × Bool)),
    ∀ (commonArc : List (Fin m × Bool)),
    ∀ (arcAfter : List (Fin m × Bool)),
    ∀ (_ : middle = arcBefore ++ commonArc ++ arcAfter),
    ∀ (_ : arcBefore <:+: beforeTail),
    ∀ (_ : commonArc <:+: oldTail),
    ∀ (_ : arcAfter <:+: endTail),
    ∀ (_ : commonArc ≠ [] →
      smoothHead.length + arcBefore.length = max smoothHead.length beforeTail.length ∧
        smoothHead.length + arcBefore.length + commonArc.length =
          min (smoothHead.length + middle.length) (beforeTail.length + oldTail.length)),
    ∀ k : ℕ, ∃ j : ℕ,
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) + ((n : ℚ) - 490) ≤
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) := by
  classical
  intro retainedTail originalEndCap canonicalEndCap hOriginalEndCapWord hCanonicalEndCapWord
    hOriginalTailExact hCanonicalLower hCanonicalRoot rawCanonical hCanonicalRawBound
    hCanonicalRaw ownCount ownRemainder hOwnLength turnP turnLeftCap turnRightCap turnMiddle
    turnTail hTurnLeftFree hTurnRightFree hTurnMiddleInRaw hTurnCases hTurnPrefixFree
    turnTailCut ownTail oldTail endTail hOwnTailShort hOwnTailInFraction hOldTailInOriginal
    beforeTail hBeforeTailWord hNoFifteen hEndNoFifteen smoothHead smoothTail hSmoothWord
    arcBefore commonArc arcAfter hSmoothingParts hArcBefore hCommonArc hArcAfter
    hCommonArcPosition
  let old := (hprev r le_rfl).toRankCoreHypotheses
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hCanonicalRawRetained (hCommonNonempty : commonArc ≠ []) :
      rawCanonical.toWord.length < 153 * canonicalRoot.toWord.length := by
    exact canonical_raw_retained_arc m n hbound r B A X Y L u R N a J hmark sourceLeftCap
      normalizedMiddle hSourceLeftFree matchedTrace matchedRest hMatchedSourceTrace
      canonicalBody canonicalRoot canonicalBefore canonicalAfter hCanonicalBody
      hCanonicalPeriodLength hMatchedRightEndpoint rawCanonical hCanonicalRawBound turnTailCut
      hNoFifteen commonArc hCommonArc hCommonNonempty
  have hCommonArcInOriginal : commonArc <:+: D.toWord := hCommonArc.trans
    (hOldTailInOriginal.trans
      (show actualTail <:+: D.toWord from ⟨u, [], by simpa only [List.append_nil] using
          hDword.symm⟩))
  have hActualPeriodArc : List.IsRotated
      (smoothD₃.toWord ++ arcBefore ++ commonArc ++ arcAfter) C.toWord := by
    simpa only [hSmoothingParts, List.append_assoc] using hCrotation
  exact paired_cut_cost_of_protected_arc m n hm hn hbound r hr triangles hprev B A X Y L u R N a J
    hmark D U hU C hC actualTail hDword hNextTail hOldMark hSourceRemoved smoothD₁ smoothD₂
    smoothD₃ middle hCrotation hSamePowerFamily hSmoothingTriangle hRawUpper previousPrefix
    hPreviousPrefix sourceRightCap normalizedRightCap normalizedMiddle hRightCapClass matchedTrace
    matchedRest canonicalLeft canonicalBody canonicalRight canonicalRoot canonicalPower
    hCanonicalRelator hCanonicalFraction canonicalAfter hCanonicalNonempty hMatchedRightEndpoint
    hOriginalEndCapWord hCanonicalEndCapWord hOriginalTailExact hCanonicalLower hCanonicalRoot
    hCanonicalRaw ownCount ownRemainder hOwnLength turnP turnLeftCap turnRightCap turnMiddle
    turnTail hTurnLeftFree hTurnRightFree hTurnMiddleInRaw hTurnCases hTurnPrefixFree hOwnTailShort
    hOwnTailInFraction hBeforeTailWord hNoFifteen hEndNoFifteen hSmoothWord arcBefore commonArc
    arcAfter hSmoothingParts hArcBefore hCommonArc hArcAfter hCommonArcPosition
    hCanonicalRawRetained hCommonArcInOriginal hActualPeriodArc

end Smoothing

include m n hm hn hbound r hr triangles hprev B A X Y L u R N a J hmark D U in
private theorem paired_cut_cost_of_normalized_period
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D))
    (c : FreeGroup (Fin m)) (hcrel : c ^ n ∈ relators n (r + 1)) (C : FreeGroup (Fin m))
    (hC : IsCyclicallyCanonical n r C)
    (actualTail : List (Fin m × Bool)) (hDword : D.toWord = u ++ actualTail)
    (hNextTail : actualTail <+: R)
    (hOldMark : (([], u, actualTail), a) ∈
          (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
            (by omega) D 47 (by norm_num)).toFinset)
    (hSourceRemoved : (n : ℚ) - 138 < (u.length : ℚ) / a.toWord.length)
    (smoothD₁ smoothD₂ smoothD₃ : FreeGroup (Fin m))
    (middle : List (Fin m × Bool)) (hProtected : (List.replicate 15 c.toWord).flatten <:+: middle)
    (hCrotation : smoothD₃.toWord ++ middle ~r C.toWord)
    (hSamePowerFamily : ∀ (M : ℕ),
      (rankCanonicalForm n r (U ^ (M + 1))).toWord =
        FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord ++ middle ++
              (List.replicate M (smoothD₃.toWord ++ middle)).flatten ++
            smoothD₁.toWord ++
          FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord))
    (hSmoothingWord : U.toWord =
      FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord ++ middle ++
        (smoothD₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord)))
    (hSmoothingTriangle : IsCanonicalTriangle n r smoothD₁ smoothD₂ smoothD₃)
    (hRawUpper : u.length < (n + 15) * a.toWord.length)
    (previousPrefix : List (Fin m × Bool)) (hPreviousPrefix : previousPrefix ++ D.toWord = L)
    (sourceLeftCap sourceRightCap normalizedRightCap : FreeGroup (Fin m))
    (normalizedMiddle : List (Fin m × Bool))
    (hSourceLeftFree : IsPowerFreeModulo n (r + 1 - 1) 15 sourceLeftCap)
    (hRightCapClass : (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 - 1),
      relators n i)) :
          FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 -
      1), relators n i))
        sourceRightCap =
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 - 1), relators n i)) :
          FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ r + 1 -
      1), relators n i))
        normalizedRightCap)
    (matchedTrace matchedRest : List (Fin m × Bool))
    (hMatchedSourceTrace : u = sourceLeftCap.toWord ++ matchedTrace ++ matchedRest)
    (canonicalLeft canonicalBody canonicalRight : List (Fin m × Bool))
    (canonicalRoot : FreeGroup (Fin m)) (canonicalPower : ℕ)
    (hCanonicalMax : IsMaximalRankOccurrence n (r + 1) (rankCanonicalForm n r D) canonicalLeft
      canonicalBody canonicalRight)
    (hCanonicalRelator : canonicalRoot ^ n ∈ relators n (r + 1))
    (hCanonicalFraction : canonicalBody <+: (List.replicate canonicalPower
      canonicalRoot.toWord).flatten)
    (hActualOutput : U =
      rankCanonicalForm n (r + 1 - 1)
        (FreeGroup.mk canonicalLeft * (canonicalRoot ^ n)⁻¹ * FreeGroup.mk canonicalBody *
      FreeGroup.mk canonicalRight))
    (canonicalBefore canonicalAfter : List (Fin m × Bool))
    (hCanonicalBody : canonicalBody = canonicalBefore ++ matchedTrace ++ canonicalAfter)
    (hCanonicalPeriodLength : canonicalRoot.toWord.length = a.toWord.length)
    (hCanonicalLeftWord : (FreeGroup.mk canonicalLeft).toWord = canonicalLeft)
    (hActualLeftFree : IsPowerFreeModulo n r 15 (FreeGroup.mk canonicalLeft))
    (hCanonicalNonempty : canonicalRoot.toWord ≠ [])
    (hMatchedRightEndpoint : min (matchedTrace ++ matchedRest).length normalizedMiddle.length =
      min (matchedTrace ++ canonicalAfter).length normalizedMiddle.length)
    (hMatchedTailInOriginal : List.drop (matchedTrace ++ matchedRest).length normalizedMiddle <+:
      actualTail) :
    let retainedTail := List.drop (matchedTrace ++ matchedRest).length normalizedMiddle
    let originalEndCap := FreeGroup.mk (List.drop ((matchedTrace ++ matchedRest).length -
      normalizedMiddle.length) sourceRightCap.toWord)
    let canonicalEndCap := FreeGroup.mk (List.drop ((matchedTrace ++ canonicalAfter).length -
      normalizedMiddle.length) normalizedRightCap.toWord)
    ∀ (_ : originalEndCap.toWord = List.drop ((matchedTrace ++ matchedRest).length -
      normalizedMiddle.length) sourceRightCap.toWord),
    ∀ (_ : canonicalEndCap.toWord =
      List.drop ((matchedTrace ++ canonicalAfter).length - normalizedMiddle.length)
      normalizedRightCap.toWord),
    ∀ (_ : actualTail = retainedTail ++ originalEndCap.toWord),
    ∀ (_ : canonicalRight = retainedTail ++ canonicalEndCap.toWord),
    ∀ (_ : IsPowerFreeModulo n r 15 canonicalEndCap),
    ∀ (_ : canonicalBody.length < (n + 45) * canonicalRoot.toWord.length),
    ∀ (_ : (n - 168) * canonicalRoot.toWord.length < canonicalBody.length),
    ∀ (_ : IsPrimitive canonicalRoot ∧ FreeGroup.IsCyclicallyReduced canonicalRoot.toWord),
    ∀ k : ℕ, ∃ j : ℕ,
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) + ((n : ℚ) - 490) ≤
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) := by
  classical
  intro retainedTail originalEndCap canonicalEndCap hOriginalEndCapWord hCanonicalEndCapWord
    hOriginalTailExact hCanonicalTailExact hCanonicalEndCapFree hCanonicalUpper hCanonicalLower
    hCanonicalRoot
  let old := (hprev r le_rfl).toRankCoreHypotheses
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  let rawCanonical := (canonicalRoot ^ n)⁻¹ * FreeGroup.mk canonicalBody
  have hCanonicalRawBound (margin : ℕ) (hMargin : margin ≤ n) (hPositiveMargin : 45 ≤ margin)
      (hLower : (n - margin) * canonicalRoot.toWord.length < canonicalBody.length) :
      rawCanonical.toWord.length < margin * canonicalRoot.toWord.length := by
    exact canonical_raw_margin_bound m n canonicalBody canonicalRoot canonicalPower
      hCanonicalFraction hCanonicalNonempty hCanonicalUpper hCanonicalRoot margin hMargin
      hPositiveMargin hLower
  have hCanonicalRaw := hCanonicalRawBound 168 ((Nat.le_add_right 168 323).trans hbound)
    (Nat.le_add_right 45 123) hCanonicalLower
  have hCanonicalSourceCan : rankCanonicalForm n r D ∈ canonicalWords n (r + 1 - 1) := by
    simpa only [Nat.add_sub_cancel] using rankCanonicalForm_mem old D
  obtain ⟨ownCount, ownRemainder, hOwnPrefix, hOwnRemainderShort, hOwnDecomp⟩ :=
    PowerRemainder.exists_of_prefix_power canonicalRoot.toWord canonicalBody hCanonicalNonempty
      canonicalPower hCanonicalFraction
  have hOwnLength : canonicalBody.length = ownCount * canonicalRoot.toWord.length +
      ownRemainder.length := by
    rw [hOwnDecomp, List.length_append, PowerRemainder.length_flatten_replicate]
  have hOwnFifteen : 15 ≤ ownCount := by
    by_contra hSmall
    have hmul := Nat.mul_le_mul_right canonicalRoot.toWord.length (by omega : ownCount + 1 ≤ n -
        168)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hActualCuts := exists_actual_near_turn_output_cuts m n hm hn hbound r
    (fun i hi => (hprev i hi).toRankCoreHypotheses)
    (rankCanonicalForm n r D) U canonicalRoot rawCanonical (rankCanonicalForm_mem old D)
    canonicalLeft canonicalBody canonicalRight ownRemainder hCanonicalMax hCanonicalRelator
    ownCount hOwnPrefix hOwnRemainderShort hOwnFifteen hOwnDecomp rfl
    (by simpa only [Nat.add_sub_cancel] using hActualOutput)
  obtain ⟨turnP, turnLeftCap, turnRightCap, turnMiddle, turnTail,
    hTurnPrefix, hTurnSuffix, hTurnSuffixLength, hTurnWord,
    hTurnLeftFree, hTurnRightFree, hTurnMiddleInRaw, hTurnCases⟩ := hActualCuts
  have hTurnPrefixFree : IsPowerFreeModulo n r 15 turnP := by
    apply hActualLeftFree.of_infix
    rw [hCanonicalLeftWord]
    exact hTurnPrefix.isInfix
  let turnTailCut := (canonicalBody ++ canonicalRight).length - turnTail.length
  let ownTail := canonicalBody.drop turnTailCut
  let oldTail := retainedTail.drop (turnTailCut - canonicalBody.length)
  let endTail := canonicalEndCap.toWord.drop
    (turnTailCut - (canonicalBody.length + retainedTail.length))
  have hTurnTailDrop : turnTail = (canonicalBody ++ canonicalRight).drop turnTailCut :=
    List.suffix_iff_eq_drop.mp hTurnSuffix
  have hTurnTailParts : turnTail = ownTail ++ oldTail ++ endTail := by
    simpa only [ownTail, oldTail, endTail, hCanonicalTailExact, List.drop_append,
      List.append_assoc, Nat.sub_sub] using hTurnTailDrop
  have hOwnTailShort : ownTail.length < 30 * canonicalRoot.toWord.length := by
    have hLength := hTurnSuffix.length_le
    have hPositiveLength := List.length_pos_iff.mpr hCanonicalNonempty
    simp only [List.length_append] at hLength
    dsimp only [ownTail, turnTailCut]
    simp only [List.length_drop, List.length_append]
    omega
  have hOwnTailInFraction : ownTail <:+: (List.replicate canonicalPower
      canonicalRoot.toWord).flatten :=
    (List.drop_suffix turnTailCut canonicalBody).isInfix.trans hCanonicalFraction.isInfix
  have hOldTailInOriginal : oldTail <:+: actualTail :=
    (List.drop_suffix _ retainedTail).isInfix.trans hMatchedTailInOriginal.isInfix
  have hEndTailInCap : endTail <:+: canonicalEndCap.toWord := (List.drop_suffix _ _).isInfix
  let beforeTail := turnP.toWord ++ turnLeftCap.toWord ++ turnMiddle ++ turnRightCap.toWord ++
      ownTail
  have hBeforeTailWord : U.toWord = beforeTail ++ oldTail ++ endTail := by
    rw [hTurnWord, hTurnTailParts]
    simp only [beforeTail, List.append_assoc]
  have hNoFifteen (F : FreeGroup (Fin m)) (hF : IsPowerFreeModulo n r 15 F)
      (b' : FreeGroup (Fin m)) (hb' : b' ^ n ∈ relators n (r + 1)) :
      ¬(List.replicate 15 b'.toWord).flatten <:+: F.toWord :=
    not_rank_power_fifteen_in_free_fragment n (r + 1) (by omega) (by omega) F
      (by simpa only [Nat.add_sub_cancel] using hF) F.toWord (List.infix_refl _) b' hb'
  have hEndNoFifteen (b' : FreeGroup (Fin m)) (hb' : b' ^ n ∈ relators n (r + 1)) :
      ¬(List.replicate 15 b'.toWord).flatten <:+: endTail :=
    not_rank_power_fifteen_in_free_fragment n (r + 1) (by omega) (by omega) canonicalEndCap
      (by simpa only [Nat.add_sub_cancel] using hCanonicalEndCapFree) endTail hEndTailInCap b' hb'
  let smoothHead := FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord
  let smoothTail := smoothD₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator
    U.toWord)
  have hSmoothStart := smoothing_start_before_tail U.toWord smoothHead middle smoothTail
    beforeTail oldTail endTail _ hSmoothingWord hBeforeTailWord hProtected (hEndNoFifteen c hcrel)
  have hSmoothingArc := select_smoothing_arc U.toWord smoothHead middle smoothTail
    beforeTail oldTail endTail hSmoothingWord hBeforeTailWord hSmoothStart
  obtain ⟨arcBefore, commonArc, arcAfter, hSmoothingParts, hArcBefore, hCommonArc, hArcAfter,
    hCommonArcPosition⟩ := hSmoothingArc
  exact paired_cut_cost_of_smoothing_arcs m n hm hn hbound r hr triangles hprev B A X Y L u R N a J
    hmark D U hU C hC actualTail hDword hNextTail hOldMark hSourceRemoved smoothD₁ smoothD₂
    smoothD₃ middle hCrotation hSamePowerFamily hSmoothingTriangle hRawUpper previousPrefix
    hPreviousPrefix sourceLeftCap sourceRightCap normalizedRightCap normalizedMiddle
    hSourceLeftFree hRightCapClass matchedTrace matchedRest hMatchedSourceTrace
    canonicalLeft canonicalBody canonicalRight canonicalRoot canonicalPower hCanonicalRelator
    hCanonicalFraction canonicalBefore canonicalAfter hCanonicalBody hCanonicalPeriodLength
    hCanonicalNonempty hMatchedRightEndpoint hOriginalEndCapWord hCanonicalEndCapWord
    hOriginalTailExact hCanonicalLower hCanonicalRoot hCanonicalRawBound hCanonicalRaw ownCount
    ownRemainder hOwnLength turnP turnLeftCap turnRightCap turnMiddle turnTail hTurnLeftFree
    hTurnRightFree hTurnMiddleInRaw hTurnCases hTurnPrefixFree hOwnTailShort hOwnTailInFraction
    hOldTailInOriginal hBeforeTailWord hNoFifteen hEndNoFifteen hSmoothingWord arcBefore commonArc
    arcAfter hSmoothingParts hArcBefore hCommonArc hArcAfter hCommonArcPosition

include m n hm hn hbound r hr triangles hprev B A X Y L u R N a J hmark D U in
private theorem paired_cut_cost_of_previous_cuts
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D))
    (c : FreeGroup (Fin m)) (hcrel : c ^ n ∈ relators n (r + 1)) (C : FreeGroup (Fin m))
    (hC : IsCyclicallyCanonical n r C)
    (actualTail : List (Fin m × Bool)) (hDword : D.toWord = u ++ actualTail)
    (hPreviousD : D.toWord <:+ L)
    (hNextTail : actualTail <+: R) (hMaxD : IsMaximalRankOccurrence n (r + 1) D [] u actualTail)
    (hSourceCounted : (47 : ℚ) * a.toWord.length ≤ u.length)
    (hOldMark : (([], u, actualTail), a) ∈
          (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
            (by omega) D 47 (by norm_num)).toFinset)
    (hSourceRemoved : (n : ℚ) - 138 < (u.length : ℚ) / a.toWord.length)
    (smoothD₁ smoothD₂ smoothD₃ : FreeGroup (Fin m))
    (middle : List (Fin m × Bool)) (hProtected : (List.replicate 15 c.toWord).flatten <:+: middle)
    (hCrotation : smoothD₃.toWord ++ middle ~r C.toWord)
    (hSamePowerFamily : ∀ (M : ℕ),
      (rankCanonicalForm n r (U ^ (M + 1))).toWord =
        FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord ++ middle ++
              (List.replicate M (smoothD₃.toWord ++ middle)).flatten ++
            smoothD₁.toWord ++
          FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord))
    (hSmoothingWord : U.toWord =
      FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord ++ middle ++
        (smoothD₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord)))
    (hSmoothingTriangle : IsCanonicalTriangle n r smoothD₁ smoothD₂ smoothD₃)
    (hRawUpper : u.length < (n + 15) * a.toWord.length)
    (hRoot : IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord) :
    ∀ k : ℕ, ∃ j : ℕ,
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) + ((n : ℚ) - 490) ≤
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) := by
  classical
  obtain ⟨previousPrefix, hPreviousPrefix⟩ := hPreviousD
  have hPreviousWord : A.toWord = previousPrefix ++ u ++ actualTail ++ (u ++ R) := by
    have hAword := ((isMaximalRankOccurrence_iff n (r + 1) A L u R).mp hmark.maximal).2.1
    rw [← hPreviousPrefix, hDword] at hAword
    simpa only [List.append_assoc] using hAword
  obtain ⟨sourceLeftCap, sourceRightCap, normalizedLeftCap, normalizedRightCap,
    normalizedMiddle, hSourceMatchedCuts, hNormalizedMatchedCuts,
    hSourceLeftFree, hSourceRightFree, hNormalizedLeftFree, hNormalizedRightFree,
    hLeftCapClass, hRightCapClass⟩ :=
    exists_normalized_long_initial_factor_coupled_caps m n hm hn hbound (r + 1) (by omega)
      (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
      A D a (by simpa only [Nat.add_sub_cancel] using hmark.canonical)
      previousPrefix u actualTail (u ++ R) hPreviousWord hDword hmark.relator J
      hmark.fractional (by exact_mod_cast hSourceCounted)
  obtain ⟨matchedTrace, matchedRest, matchedMiddleTail, hMatchedSourceTrace,
    hMatchedMiddleTrace, hMatchedTraceLoss, hMatchedTraceLong⟩ :=
    exists_common_initial_trace_of_coupled_free_caps m n hm hn hbound (r + 1) (by omega)
      (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
      D a sourceLeftCap sourceRightCap u actualTail normalizedMiddle hDword
      hSourceMatchedCuts hmark.relator J hmark.fractional
      (by exact_mod_cast hSourceCounted) hSourceLeftFree hSourceRightFree
  have hMatchedNormalizedTrace : (rankCanonicalForm n r D).toWord =
      normalizedLeftCap.toWord ++ matchedTrace ++ (matchedMiddleTail ++ normalizedRightCap.toWord)
          := by
    simpa only [Nat.add_sub_cancel, hMatchedMiddleTrace, List.append_assoc] using
        hNormalizedMatchedCuts
  let old := (hprev r le_rfl).toRankCoreHypotheses
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  obtain ⟨matchedRoot, hMatchedRootRelator, hMatchedRootLength, hMatchedTailPeriod,
    hMatchedConjugate⟩ := exists_rank_period_at_cut m n hm hn hbound (r + 1) (by omega)
      (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) a hmark.relator
      sourceLeftCap.toWord (matchedTrace ++ matchedRest) J
      (by simpa only [hMatchedSourceTrace, List.append_assoc] using hmark.fractional)
  have hMatchedFraction : matchedTrace <+: (List.replicate J matchedRoot.toWord).flatten :=
    (List.prefix_append matchedTrace matchedRest).trans hMatchedTailPeriod
  have hOriginalPhase : sourceLeftCap * matchedRoot ^ n * sourceLeftCap⁻¹ = a ^ n := by
    rw [← hMatchedConjugate n]
    simp only [FreeGroup.mk_toWord, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  have hRelatorClass : f (FreeGroup.mk normalizedLeftCap.toWord * matchedRoot ^ n *
      (FreeGroup.mk normalizedLeftCap.toWord)⁻¹) = f (a ^ n) := by
    exact normalized_relator_class m n r a sourceLeftCap normalizedLeftCap hLeftCapClass
      matchedRoot hOriginalPhase
  have hU' : U = rankCanonicalForm n r ((a ^ n)⁻¹ * rankCanonicalForm n r D) :=
    hU.trans (rankCanonicalForm_mul_right old ((a ^ n)⁻¹) D).symm
  obtain ⟨canonicalLeft, canonicalBody, canonicalRight, canonicalRoot, canonicalPower,
    hCanonicalMax, hCanonicalRelator, hCanonicalFraction, hCanonicalRootLength,
    hCanonicalTraceLength, hActualOutput, hActualTurn, canonicalBefore, canonicalAfter,
    hCanonicalPrefix, hCanonicalSuffix, hCanonicalBody, hCanonicalConjugate,
        hCanonicalWholePhase⟩ :=
    exists_rank_turn_of_long_trace_and_conjugated_power_class m n hm hn hbound
      (r + 1) (by omega) (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
      (rankCanonicalForm n r D) U matchedRoot (a ^ n)
      (by simpa only [Nat.add_sub_cancel] using rankCanonicalForm_mem old D)
      normalizedLeftCap.toWord matchedTrace (matchedMiddleTail ++ normalizedRightCap.toWord)
      hMatchedNormalizedTrace hMatchedRootRelator J hMatchedFraction
      (by simpa only [hMatchedRootLength] using hMatchedTraceLong)
      hRelatorClass (by simpa only [Nat.add_sub_cancel] using hU')
  have hCanonicalPeriodLength : canonicalRoot.toWord.length = a.toWord.length :=
    hCanonicalRootLength.trans hMatchedRootLength
  have hCanonicalRetained : u.length < canonicalBody.length + 30 * a.toWord.length := by omega
  have hCanonicalLeftWord : (FreeGroup.mk canonicalLeft).toWord = canonicalLeft := by
    rw [FreeGroup.toWord_mk, hCanonicalMax.reduced_parts.1.reduce_eq]
  have hActualLeftFree : IsPowerFreeModulo n r 15 (FreeGroup.mk canonicalLeft) := by
    apply (show IsPowerFreeModulo n r 15 normalizedLeftCap from by
      simpa only [Nat.add_sub_cancel] using hNormalizedLeftFree).of_infix
    rw [hCanonicalLeftWord, hCanonicalPrefix]
    exact List.infix_append_left
  have hCanonicalGrowth : canonicalBody.length < u.length + 30 * a.toWord.length :=
    normalized_rank_fraction_length_lt_source_add_thirty m n hm hn hbound
      (r + 1) (by omega) (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
      D a canonicalRoot sourceLeftCap sourceRightCap normalizedLeftCap normalizedRightCap
      u actualTail normalizedMiddle matchedTrace matchedRest matchedMiddleTail
      canonicalLeft canonicalBody canonicalRight canonicalBefore canonicalAfter
      hMaxD hSourceMatchedCuts hMatchedSourceTrace hMatchedMiddleTrace
      hCanonicalPrefix hCanonicalSuffix hCanonicalBody hmark.relator hCanonicalRelator
      hCanonicalPeriodLength J canonicalPower hmark.fractional hCanonicalFraction
      hMatchedTraceLong hNormalizedLeftFree hNormalizedRightFree
  have hOriginalMatchedMax : IsMaximalRankOccurrence n (r + 1) D []
      (sourceLeftCap.toWord ++ (matchedTrace ++ matchedRest)) actualTail := by
    simpa only [hMatchedSourceTrace, List.append_assoc] using hMaxD
  have hCanonicalMatchedMax : IsMaximalRankOccurrence n (r + 1)
      (rankCanonicalForm n r D) canonicalLeft
      (canonicalBefore ++ (matchedTrace ++ canonicalAfter)) canonicalRight := by
    simpa only [hCanonicalBody, List.append_assoc] using hCanonicalMax
  have hCanonicalMatchedWord : (rankCanonicalForm n r D).toWord =
      canonicalLeft ++ canonicalBefore ++ normalizedMiddle ++ normalizedRightCap.toWord := by
    simpa only [Nat.add_sub_cancel, hCanonicalPrefix, List.append_assoc] using
        hNormalizedMatchedCuts
  have haNonempty : a.toWord ≠ [] := fun h =>
    hRoot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  have hCanonicalNonempty : canonicalRoot.toWord ≠ [] := by
    intro h
    have hLength := congrArg List.length h
    rw [hCanonicalPeriodLength, List.length_nil] at hLength
    exact haNonempty (List.length_eq_zero_iff.mp hLength)
  obtain ⟨hMatchedRightEndpoint, hMatchedRightTail,
    hMatchedTailInOriginal, hMatchedTailInNormalized, hOriginalTailCut, hCanonicalTailCut⟩ :=
    maximal_rank_occurrences_shared_middle_right_tail_eq
      D (rankCanonicalForm n r D) a canonicalRoot
      [] sourceLeftCap.toWord (matchedTrace ++ matchedRest) actualTail sourceRightCap.toWord
      canonicalLeft canonicalBefore (matchedTrace ++ canonicalAfter) canonicalRight
      normalizedRightCap.toWord normalizedMiddle hOriginalMatchedMax hCanonicalMatchedMax
      (by simpa only [List.nil_append] using hSourceMatchedCuts) hCanonicalMatchedWord
      hmark.relator hCanonicalRelator haNonempty hCanonicalNonempty hCanonicalPeriodLength
      J canonicalPower
      (by simpa only [hMatchedSourceTrace, List.append_assoc] using hmark.fractional)
      (by simpa only [hCanonicalBody, List.append_assoc] using hCanonicalFraction)
      (by simp only [List.length_append]; omega)
      (by rw [hCanonicalPeriodLength]; simp only [List.length_append]; omega)
  let retainedTail := normalizedMiddle.drop (matchedTrace ++ matchedRest).length
  let originalEndCap := FreeGroup.mk
    (sourceRightCap.toWord.drop ((matchedTrace ++ matchedRest).length - normalizedMiddle.length))
  let canonicalEndCap := FreeGroup.mk
    (normalizedRightCap.toWord.drop ((matchedTrace ++ canonicalAfter).length -
        normalizedMiddle.length))
  have hOriginalEndCapWord : originalEndCap.toWord =
      sourceRightCap.toWord.drop ((matchedTrace ++ matchedRest).length - normalizedMiddle.length)
          := by
    exact FreeGroup.toWord_mk.trans
      (FreeGroup.isReduced_toWord.infix (List.drop_suffix _ _).isInfix).reduce_eq
  have hCanonicalEndCapWord : canonicalEndCap.toWord =
      normalizedRightCap.toWord.drop ((matchedTrace ++ canonicalAfter).length -
          normalizedMiddle.length) := by
    exact FreeGroup.toWord_mk.trans
      (FreeGroup.isReduced_toWord.infix (List.drop_suffix _ _).isInfix).reduce_eq
  have hOriginalTailExact : actualTail = retainedTail ++ originalEndCap.toWord := by
    simpa only [retainedTail, hOriginalEndCapWord] using hOriginalTailCut
  have hCanonicalTailExact : canonicalRight = retainedTail ++ canonicalEndCap.toWord := by
    simpa only [retainedTail, hCanonicalEndCapWord, hMatchedRightTail] using hCanonicalTailCut
  have hOriginalEndCapFree : IsPowerFreeModulo n r 15 originalEndCap := by
    exact original_final_cap_is_power_free m n r sourceRightCap normalizedMiddle
      hSourceRightFree matchedTrace matchedRest originalEndCap hOriginalEndCapWord
  have hCanonicalEndCapFree : IsPowerFreeModulo n r 15 canonicalEndCap := by
    apply (show IsPowerFreeModulo n r 15 normalizedRightCap from by
      simpa only [Nat.add_sub_cancel] using hNormalizedRightFree).of_infix
    rw [hCanonicalEndCapWord]
    exact (List.drop_suffix _ _).isInfix
  have hCanonicalUpper : canonicalBody.length < (n + 45) * canonicalRoot.toWord.length := by
    rw [hCanonicalPeriodLength]
    have hUpper := hRawUpper
    simp only [Nat.add_mul] at hUpper ⊢
    omega
  have hCanonicalLarge : ((n : ℚ) - 168) * canonicalRoot.toWord.length <
      (canonicalBody.length : ℚ) := by
    exact canonical_body_large_measure m n r B A X Y L u R N a J hmark canonicalBody
      canonicalRoot hCanonicalPeriodLength hCanonicalRetained
  have hCanonicalLower : (n - 168) * canonicalRoot.toWord.length < canonicalBody.length := by
    exact canonical_body_lower_length m n hbound canonicalBody canonicalRoot hCanonicalLarge
  have hCanonicalRoot := root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega)
    canonicalRoot hCanonicalRelator
  exact paired_cut_cost_of_normalized_period m n hm hn hbound r hr triangles hprev B A X Y L u R N
    a J hmark D U hU c hcrel C hC actualTail hDword hNextTail hOldMark hSourceRemoved
    smoothD₁ smoothD₂ smoothD₃ middle hProtected hCrotation hSamePowerFamily hSmoothingWord
    hSmoothingTriangle hRawUpper previousPrefix hPreviousPrefix sourceLeftCap sourceRightCap
    normalizedRightCap normalizedMiddle hSourceLeftFree hRightCapClass matchedTrace matchedRest
    hMatchedSourceTrace canonicalLeft canonicalBody canonicalRight canonicalRoot
    canonicalPower hCanonicalMax hCanonicalRelator hCanonicalFraction hActualOutput canonicalBefore
    canonicalAfter hCanonicalBody hCanonicalPeriodLength hCanonicalLeftWord hActualLeftFree
    hCanonicalNonempty hMatchedRightEndpoint hMatchedTailInOriginal hOriginalEndCapWord
    hCanonicalEndCapWord hOriginalTailExact hCanonicalTailExact hCanonicalEndCapFree
    hCanonicalUpper hCanonicalLower hCanonicalRoot

end PairedCost

/-- The smoothing arc either contains a guard or has mass bounded by 352.
A guard in the common arc witnesses the positive retained tail required for
the source and target boundary cuts. -/
theorem short_complement_periodic_family_paired_cut_cost (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B A : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ)
    (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J)
    (hshort : u.length ≤ B.toWord.length)
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hbshort : b.length < a.toWord.length)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hk : k < n + 15)
    (cut : ℕ) (D : FreeGroup (Fin m))
    (hDsource : D = FreeGroup.mk (B.toWord.rotate cut))
    (hposition : L.length = X.length + cut)
    (hD : IsCyclicallyCanonical n r D)
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hprefix : u <+: D.toWord)
    (U : FreeGroup (Fin m))
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D))
    (htail : u.length < D.toWord.length)
    (c : FreeGroup (Fin m)) (hc : IsPrimitive c) (hcrel : c ^ n ∈ relators n (r + 1))
    (hcoreMark : (List.replicate 45 c.toWord).flatten <:+:
      FreeGroup.reduceCyclically U.toWord)
    (C : FreeGroup (Fin m))
    (hperiodic : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (U ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) C.toWord).flatten ++ Z.toWord)
    (hC : IsCyclicallyCanonical n r C)
    (hCnon : C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) :
    ∀ k : ℕ, ∃ j : ℕ,
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) + ((n : ℚ) - 490) ≤
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) := by
  classical
  have _ := hcore
  have _ := hnon
  have _ := hshort
  have _ := hD
  have _ := hDnon
  have _ := hCnon
  obtain ⟨actualTail, hDword, hTailNonempty, hPreviousD, hNextTail, hMaxD⟩ :=
    exists_maximal_short_greedy_period_prefix_with_tail m n hm hn hbound r
      (fun i hi => (hprev i hi).toRankCoreHypotheses) B A hB.cyclicallyReduced
      X Y L u R N a J hmark cut D hDsource hposition hprefix htail
  have hSourceCounted : (47 : ℚ) * a.toWord.length ≤ u.length := by
    have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    have hlarge := hmark.large
    have hlength : (0 : ℚ) ≤ a.toWord.length := Nat.cast_nonneg _
    have hcoef : (47 : ℚ) ≤ (n : ℚ) - 138 := by linarith only [hnQ]
    exact (mul_le_mul_of_nonneg_right hcoef hlength).trans hlarge.le
  have hOldMark : (([], u, actualTail), a) ∈
      (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega) (by omega) D 47
          (by norm_num)).toFinset := by
    exact (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega) (by omega) D
      47 (by norm_num)).mem_toFinset.mpr ⟨hMaxD, hmark.relator, J, hmark.fractional, hSourceCounted⟩
  have hSourceRemoved : (n : ℚ) - 138 < (u.length : ℚ) / a.toWord.length := by
    have hapos : (0 : ℚ) < a.toWord.length := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun hz =>
        (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega)
          a hmark.relator).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)))
    exact (lt_div_iff₀ hapos).mpr hmark.large
  have hUcan : U ∈ canonicalWords n r := by
    rw [hU]
    exact rankCanonicalForm_mem (hprev r le_rfl).toRankCoreHypotheses _
  obtain ⟨smoothP, smoothQ, smoothX, smoothD₁, smoothD₂, smoothD₃, hSquare,
    middle, hCoreCut, hProtected, hCrotation, hSamePowerFamily⟩ :=
    exists_actual_smoothing_period_of_cyclic_core_marker (by omega)
      (hprev r le_rfl).toRankCoreHypotheses U hUcan c hc hcrel hcoreMark C hperiodic
  have hSmoothingWord : U.toWord =
      (FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord) ++ middle ++
        (smoothD₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord)) := by
    have h := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically U.toWord
    rw [hCoreCut] at h
    simpa only [List.append_assoc] using h.symm
  have hSmoothingTriangle : IsCanonicalTriangle n r smoothD₁ smoothD₂ smoothD₃ :=
    ((triangleRealizes_iff n r U U smoothP smoothQ smoothX smoothD₁ smoothD₂ smoothD₃).mp hSquare).1
  have hRawUpper : u.length < (n + 15) * a.toWord.length := by
    rw [hdecomp, List.length_append, PowerRemainder.length_flatten_replicate]
    calc
      k * a.toWord.length + b.length < k * a.toWord.length + a.toWord.length :=
        Nat.add_lt_add_left hbshort _
      _ = (k + 1) * a.toWord.length := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (n + 15) * a.toWord.length := Nat.mul_le_mul_right _ (by omega)
  have hRoot := root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega)
    a hmark.relator
  have hRawComplement : ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length <
      138 * a.toWord.length :=
    greedy_raw_complement_length_lt_138 (by omega) a hRoot.2
      (fun hz => hRoot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)) u J
      hmark.fractional hmark.large hRawUpper
  have hRawReduced : FreeGroup.IsReduced
      (((a ^ n)⁻¹ * FreeGroup.mk u).toWord ++ actualTail) := by
    by_cases hv : (a ^ n)⁻¹ * FreeGroup.mk u = 1
    · rw [hv, FreeGroup.toWord_one, List.nil_append]
      exact hMaxD.reduced_parts.2.2
    · simpa only [List.nil_append] using hMaxD.isReduced_complement m n hm hn hbound
        (r + 1) (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
        D [] u actualTail a hmark.relator k b hb hdecomp
        ((a ^ n)⁻¹ * FreeGroup.mk u) rfl hv
  have hRawGroup : (a ^ n)⁻¹ * D =
      FreeGroup.mk (((a ^ n)⁻¹ * FreeGroup.mk u).toWord ++ actualTail) := by
    have hDgroup : D = FreeGroup.mk u * FreeGroup.mk actualTail := by
      rw [FreeGroup.mul_mk, ← hDword, FreeGroup.mk_toWord]
    rw [hDgroup, ← mul_assoc, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]
  have hRawWord : ((a ^ n)⁻¹ * D).toWord =
      ((a ^ n)⁻¹ * FreeGroup.mk u).toWord ++ actualTail := by
    rw [hRawGroup, FreeGroup.toWord_mk, hRawReduced.reduce_eq]
  have hPreviousCanonicalCuts : ∃ leftCap retained rightCap : FreeGroup (Fin m),
      (rankCanonicalForm n r D).toWord =
        leftCap.toWord ++ retained.toWord ++ rightCap.toWord ∧
      retained.toWord <:+: D.toWord ∧ IsPowerFreeModulo n r 15 leftCap ∧
        IsPowerFreeModulo n r 15 rightCap := by
    let Aleft := FreeGroup.mk L
    have hAleft : Aleft.toWord = L := by
      rw [FreeGroup.toWord_mk, (show IsMaximalRankOccurrence _ _ _ _ _ _ from
          hmark.maximal).reduced_parts.1.reduce_eq]
    have hPrefix : Aleft.toWord <+: A.toWord := by
      rw [hAleft]
      exact ⟨u ++ R, by
        simpa only [List.append_assoc] using
          ((isMaximalRankOccurrence_iff n (r + 1) A L u R).mp hmark.maximal).2.1.symm⟩
    obtain ⟨p, e₁, e₃, hTriangle, hIncoming, hOutgoing⟩ :=
      (hprev r le_rfl).prefix_triangle A hmark.canonical Aleft hPrefix
    have hFifteenLength : 15 * a.toWord.length ≤ u.length := by
      have h47 : 47 * a.toWord.length ≤ u.length := by exact_mod_cast hSourceCounted
      exact (Nat.mul_le_mul_right a.toWord.length (by omega : 15 ≤ 47)).trans h47
    have hFifteen : (List.replicate 15 a.toWord).flatten <+: u :=
      List.prefix_of_prefix_length_le
        (flatten_replicate_prefix a.toWord (le_max_left 15 J))
        (hmark.fractional.trans (flatten_replicate_prefix a.toWord (le_max_right 15 J)))
        (by simpa only [PowerRemainder.length_flatten_replicate] using hFifteenLength)
    have hSize : e₁.toWord.length ≤ D.toWord.length := by
      by_contra hTooLong
      have hDleft : D.toWord <:+ Aleft.toWord := by simpa only [hAleft] using hPreviousD
      have hEleft : e₁.toWord <:+ Aleft.toWord := ⟨p.toWord, hIncoming.symm⟩
      have hDin : D.toWord <:+ e₁.toWord := List.suffix_of_suffix_length_le hDleft hEleft (by omega)
      have hNo := (isPowerFreeModulo_iff n r 15 e₁).mp hTriangle.free.1 a hRoot.1
        (relator_not_mem_earlier_of_definition n (r + 1) (by omega) (by omega)
          (a ^ n) hmark.relator)
      exact hNo (hFifteen.isInfix.trans ((show u <+: D.toWord from ⟨actualTail,
          hDword.symm⟩).isInfix.trans hDin.isInfix))
    obtain ⟨Xleft, hXleft⟩ := hPreviousD
    exact exists_normalized_factor_caps_of_short_ending_cut n r
      (fun i hi => (hprev i hi).toRankCoreHypotheses)
      Aleft D p e₁ e₃ Xleft (by simpa only [hAleft] using hXleft.symm)
      hTriangle hIncoming hOutgoing hSize
  exact paired_cut_cost_of_previous_cuts m n hm hn hbound r hr triangles hprev B A X Y L u R N a J
    hmark D U hU c hcrel C hC actualTail hDword hPreviousD hNextTail hMaxD hSourceCounted
    hOldMark hSourceRemoved smoothD₁ smoothD₂ smoothD₃ middle hProtected hCrotation
    hSamePowerFamily hSmoothingWord hSmoothingTriangle hRawUpper hRoot

end BurnsideX.Proof
