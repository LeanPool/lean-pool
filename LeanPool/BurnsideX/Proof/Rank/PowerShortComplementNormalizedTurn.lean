/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.CanonicalPrefixTrace
public import LeanPool.BurnsideX.Proof.Turns.PhasedTraceExtension
public import LeanPool.BurnsideX.Proof.Turns.EndpointExtensions
public import LeanPool.BurnsideX.Proof.Rank.TriangleFolds

/-! # The actual turn in a normalized cut of a greedy period -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A factor beginning in forty-seven current periods has actual matched
source/output cuts at both old prefix corrections. The retained middle is
the SAME positioned original factor; no choice of unrelated free caps is
identified. The long initial fraction excludes both covering-cap cases. -/
theorem exists_normalized_long_initial_factor_coupled_caps
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A D a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (X u tail R : List (Fin m × Bool))
    (hwordA : A.toWord = X ++ u ++ tail ++ R)
    (hwordD : D.toWord = u ++ tail)
    (ha : a ^ n ∈ relators n s) (J : ℕ)
    (hu : u <+: (List.replicate J a.toWord).flatten)
    (hlong : 47 * a.toWord.length ≤ u.length) :
    ∃ leftIn rightIn leftOut rightOut : FreeGroup (Fin m), ∃ middle : List (Fin m × Bool),
      D.toWord = leftIn.toWord ++ middle ++ rightIn.toWord ∧
      (rankCanonicalForm n (s - 1) D).toWord = leftOut.toWord ++ middle ++ rightOut.toWord ∧
      IsPowerFreeModulo n (s - 1) 15 leftIn ∧ IsPowerFreeModulo n (s - 1) 15 rightIn ∧
      IsPowerFreeModulo n (s - 1) 15 leftOut ∧ IsPowerFreeModulo n (s - 1) 15 rightOut ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators n i)) leftIn =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators n i)) leftOut ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators n i)) rightIn =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators n i)) rightOut := by
  let old := hprev (s - 1) le_rfl
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators (m := m) n i))
  let ending := FreeGroup.mk (X ++ D.toWord)
  have hEndingRed : FreeGroup.IsReduced (X ++ D.toWord) := by
    rw [hwordD]
    exact (FreeGroup.isReduced_toWord (x := A)).infix
      ⟨[], R, by simpa only [List.nil_append, List.append_assoc] using hwordA.symm⟩
  have hEndingWord : ending.toWord = X ++ u ++ tail := by
    rw [FreeGroup.toWord_mk, hEndingRed.reduce_eq, hwordD]
    simp only [List.append_assoc]
  have hEndingWordD : ending.toWord = X ++ D.toWord := by rw [hEndingWord, hwordD,
      List.append_assoc]
  have hEndingPrefix : ending.toWord <+: A.toWord := ⟨R, by rw [hEndingWord]; exact hwordA.symm⟩
  obtain ⟨p, e₁, e₃, hFirst, hFirstIn, hFirstOut⟩ := old.prefix_triangle A hA ending hEndingPrefix
  have hFree (d : FreeGroup (Fin m)) (hd : IsPowerFreeModulo n (s - 1) 15 d) :
      ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n s →
        ¬(List.replicate 15 c.toWord).flatten <:+: d.toWord := by
    intro c hc
    exact (isPowerFreeModulo_iff n (s - 1) 15 d).mp hd c
      (root_properties_of_pow_mem_relators n s (by omega) hs c hc).1
      (relator_not_mem_earlier_of_definition n s (by omega) hs (c ^ n) hc)
  have hFirstOverlap := rank_fractional_interval_intersection_lt m n hm hn hbound s hs hprev
    a ha J 15 (by omega) ending.toWord X u tail p.toWord e₁.toWord [] hEndingWord
      (by simpa only [List.append_nil] using hFirstIn) hu (hFree e₁ hFirst.free.1)
  have hEndingLength := congrArg List.length (hEndingWord.symm.trans hFirstIn)
  simp only [List.length_append] at hEndingLength hFirstOverlap
  have hFirstAfter : X.length + 31 * a.toWord.length ≤ p.toWord.length := by omega
  have hXprefix : X <+: ending.toWord := ⟨D.toWord, hEndingWordD.symm⟩
  obtain ⟨T, hT⟩ := List.prefix_of_prefix_length_le hXprefix
    (show p.toWord <+: ending.toWord from ⟨e₁.toWord, hFirstIn.symm⟩) (by omega)
  have hDsource : D.toWord = T ++ e₁.toWord := by
    apply List.append_cancel_left (as := X)
    simpa only [← hT, List.append_assoc] using hEndingWordD.symm.trans hFirstIn
  have hTlength := congrArg List.length hT
  simp only [List.length_append] at hTlength
  have hTlong : 31 * a.toWord.length ≤ T.length := by omega
  have h31u : (List.replicate 31 a.toWord).flatten <+: u :=
    List.prefix_of_prefix_length_le (flatten_replicate_prefix a.toWord (le_max_left 31 J))
      (hu.trans (flatten_replicate_prefix a.toWord (le_max_right 31 J)))
      (by simpa only [PowerRemainder.length_flatten_replicate] using
        (Nat.mul_le_mul_right a.toWord.length (by omega : 31 ≤ 47)).trans hlong)
  have h31T : (List.replicate 31 a.toWord).flatten <+: T :=
    List.prefix_of_prefix_length_le
      (h31u.trans (show u <+: D.toWord from ⟨tail, hwordD.symm⟩))
      ⟨e₁.toWord, hDsource.symm⟩
      (by simpa only [PowerRemainder.length_flatten_replicate] using hTlong)
  have hNormEnding : (rankCanonicalForm n (s - 1) ending).toWord = X ++ T ++ e₃.toWord := by
    rw [hFirstOut, ← hT]
  have hAdjustedRed : FreeGroup.IsReduced (T ++ e₃.toWord) := by
    have h := FreeGroup.isReduced_toWord (x := rankCanonicalForm n (s - 1) ending)
    rw [hNormEnding, List.append_assoc] at h
    exact h.right_of_append
  let adjusted := FreeGroup.mk (T ++ e₃.toWord)
  have hAdjustedWord : adjusted.toWord = T ++ e₃.toWord := by rw [FreeGroup.toWord_mk,
      hAdjustedRed.reduce_eq]
  have hAdjustedSuffix : adjusted.toWord <:+ (rankCanonicalForm n (s - 1) ending).toWord :=
    ⟨X, by simpa only [hAdjustedWord, List.append_assoc] using hNormEnding.symm⟩
  have hAdjustedClass : f adjusted = f D := by
    have h := rankCanonicalForm_preserves_coset old ending
    have hNormGroup : rankCanonicalForm n (s - 1) ending = FreeGroup.mk X * adjusted := by
      change rankCanonicalForm n (s - 1) ending = FreeGroup.mk X * FreeGroup.mk (T ++ e₃.toWord)
      rw [FreeGroup.mul_mk, ← List.append_assoc, ← hNormEnding, FreeGroup.mk_toWord]
    have hSourceGroup : ending = FreeGroup.mk X * D := by
      simp only [ending, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]
    change f (rankCanonicalForm n (s - 1) ending) = f ending at h
    rw [hNormGroup, hSourceGroup, map_mul, map_mul] at h
    exact mul_left_cancel h
  have hAdjustedNormal := (old.classify adjusted D).mpr hAdjustedClass
  have hInvPrefix : adjusted⁻¹.toWord <+: (rankCanonicalForm n (s - 1) ending)⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv] using invRev_isSuffix hAdjustedSuffix
  obtain ⟨q, d₁, d₃, hSecond, hSecondIn, hSecondOut⟩ := old.prefix_triangle _
    (canonicalWords_inv old _ (rankCanonicalForm_mem old ending)) adjusted⁻¹ hInvPrefix
  have hAdjustedCuts : adjusted.toWord = d₁⁻¹.toWord ++ q⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, FreeGroup.invRev_invRev] using
      congrArg FreeGroup.invRev hSecondIn
  have hD₁prefix : d₁⁻¹.toWord <+: adjusted.toWord := ⟨q⁻¹.toWord, hAdjustedCuts.symm⟩
  have hD₁size : d₁⁻¹.toWord.length ≤ T.length := by
    by_contra hTooLong
    have hTin : T <+: d₁⁻¹.toWord := List.prefix_of_prefix_length_le
      (show T <+: adjusted.toWord from ⟨e₃.toWord, hAdjustedWord.symm⟩)
      hD₁prefix (by omega)
    exact hFree d₁⁻¹ (hSecond.free.1.inv_upto hprev) a ha
      (((flatten_replicate_prefix a.toWord (by omega : 15 ≤ 31)).trans h31T).isInfix.trans
          hTin.isInfix)
  obtain ⟨middle, hMiddle⟩ := List.prefix_of_prefix_length_le hD₁prefix
    (show T <+: adjusted.toWord from ⟨e₃.toWord, hAdjustedWord.symm⟩) hD₁size
  have hQtail : q⁻¹.toWord = middle ++ e₃.toWord := by
    apply List.append_cancel_left (as := d₁⁻¹.toWord)
    simpa only [← hMiddle, List.append_assoc] using hAdjustedCuts.symm.trans hAdjustedWord
  have hNormWord : (rankCanonicalForm n (s - 1) D).toWord =
      d₃⁻¹.toWord ++ middle ++ e₃.toWord := by
    have h := congrArg FreeGroup.invRev hSecondOut
    have hBack : (rankCanonicalForm n (s - 1) adjusted).toWord = d₃⁻¹.toWord ++ q⁻¹.toWord := by
      simpa only [old.inv adjusted, FreeGroup.toWord_inv, FreeGroup.invRev_append,
        FreeGroup.invRev_invRev] using h
    simpa only [hAdjustedNormal, hQtail, List.append_assoc] using hBack
  have hClasses (x y : FreeGroup (Fin m)) (htri : IsCanonicalTriangle n (s - 1) x 1 y) : f x =
      f y := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv, mul_one] using ((isCanonicalTriangle_iff n (s - 1) x 1 y).mp
        htri).2.2.2
  refine ⟨d₁⁻¹, e₁, d₃⁻¹, e₃, middle, ?_, hNormWord,
    hSecond.free.1.inv_upto hprev, hFirst.free.1, hSecond.free.2.2.inv_upto hprev,
    hFirst.free.2.2, ?_, hClasses e₁ e₃ hFirst⟩
  · rw [hDsource, ← hMiddle]
  · simpa only [map_inv] using congrArg Inv.inv (hClasses d₁ d₃ hSecond)

/-- The two source caps select a common trace at its ORIGINAL position.
The source initial fraction loses fewer than fifteen periods at either
cap, so this same trace may be used in the matched output middle. -/
theorem exists_common_initial_trace_of_coupled_free_caps
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (D a leftIn rightIn : FreeGroup (Fin m)) (u tail middle : List (Fin m × Bool))
    (hwordD : D.toWord = u ++ tail)
    (hCuts : D.toWord = leftIn.toWord ++ middle ++ rightIn.toWord)
    (ha : a ^ n ∈ relators n s) (J : ℕ)
    (hu : u <+: (List.replicate J a.toWord).flatten)
    (hlong : 47 * a.toWord.length ≤ u.length)
    (hLeft : IsPowerFreeModulo n (s - 1) 15 leftIn)
    (hRight : IsPowerFreeModulo n (s - 1) 15 rightIn) :
    ∃ trace rest middleTail : List (Fin m × Bool),
      u = leftIn.toWord ++ trace ++ rest ∧ middle = trace ++ middleTail ∧
      u.length < trace.length + 30 * a.toWord.length ∧
      16 * a.toWord.length ≤ trace.length := by
  have hFree (d : FreeGroup (Fin m)) (hd : IsPowerFreeModulo n (s - 1) 15 d) :
      ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n s →
        ¬(List.replicate 15 c.toWord).flatten <:+: d.toWord := by
    intro c hc
    exact (isPowerFreeModulo_iff n (s - 1) 15 d).mp hd c
      (root_properties_of_pow_mem_relators n s (by omega) hs c hc).1
      (relator_not_mem_earlier_of_definition n s (by omega) hs (c ^ n) hc)
  have hSource : D.toWord = [] ++ u ++ tail := by simpa only [List.nil_append] using hwordD
  have hLeftWord : D.toWord = [] ++ leftIn.toWord ++ (middle ++ rightIn.toWord) := by
    simpa only [List.nil_append, List.append_assoc] using hCuts
  have hLeftSide := rank_fractional_interval_intersection_lt m n hm hn hbound s hs hprev
    a ha J 15 (by omega) D.toWord [] u tail [] leftIn.toWord (middle ++ rightIn.toWord)
      hSource hLeftWord hu (hFree leftIn hLeft)
  simp only [List.length_nil, Nat.zero_add] at hLeftSide
  have hLeftLength : leftIn.toWord.length < 15 * a.toWord.length := by omega
  obtain ⟨uRest, hURest⟩ := List.prefix_of_prefix_length_le
    (show leftIn.toWord <+: D.toWord from ⟨middle ++ rightIn.toWord, by simpa only
        [List.append_assoc] using hCuts.symm⟩)
    (show u <+: D.toWord from ⟨tail, hwordD.symm⟩) (by omega)
  have hRestWord : uRest ++ tail = middle ++ rightIn.toWord := by
    apply List.append_cancel_left (as := leftIn.toWord)
    simpa only [← hURest, List.append_assoc] using hwordD.symm.trans hCuts
  have hRestPrefix : uRest <+: uRest ++ tail := List.prefix_append _ _
  have hMiddlePrefix : middle <+: uRest ++ tail := ⟨rightIn.toWord, hRestWord.symm⟩
  have hSourceLength := congrArg List.length hURest
  simp only [List.length_append] at hSourceLength
  by_cases hFits : uRest.length ≤ middle.length
  · obtain ⟨middleTail, hMiddleTail⟩ := List.prefix_of_prefix_length_le hRestPrefix hMiddlePrefix
      hFits
    refine ⟨uRest, [], middleTail, ?_, hMiddleTail.symm, by omega, by omega⟩
    simpa only [List.append_nil] using hURest.symm
  · obtain ⟨rest, hRest⟩ := List.prefix_of_prefix_length_le hMiddlePrefix hRestPrefix (by omega)
    have hRightWord : D.toWord = (leftIn.toWord ++ middle) ++ rightIn.toWord ++ [] := by
      simpa only [List.append_nil] using hCuts
    have hRightSide := rank_fractional_interval_intersection_lt m n hm hn hbound s hs hprev
      a ha J 15 (by omega) D.toWord [] u tail (leftIn.toWord ++ middle) rightIn.toWord []
        hSource hRightWord hu (hFree rightIn hRight)
    have hTotal := congrArg List.length (hwordD.symm.trans hCuts)
    simp only [List.length_append, List.length_nil, Nat.zero_add] at hRightSide hTotal
    have hLoss : u.length < middle.length + 30 * a.toWord.length := by omega
    refine ⟨middle, rest, [], ?_, by simp only [List.append_nil], hLoss, by omega⟩
    rw [← hURest, ← hRest, List.append_assoc]

end BurnsideX.Proof
