/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.EssentialInteractionBoundedBase
public import LeanPool.BurnsideX.Proof.Rank.PeriodicSpanBoundary
public import LeanPool.BurnsideX.Proof.Turns.PreservedMarkerContexts

/-! # The short processed mark cannot be a boundary of a long foreign power -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem three_cyclic_markers_in_four_copies {α : Type*}
    (a marker : List α) (ha : 0 < a.length)
    (hMarker : ∃ i : ℕ, marker <:+: a.rotate i) :
    ∃ between : List α,
      marker ++ between ++ marker ++ between ++ marker <:+: (List.replicate 4 a).flatten := by
  obtain ⟨i, hInfix⟩ := hMarker
  let phase := i % a.length
  let U := a.take phase
  let V := a.drop phase
  have hCut : a = U ++ V := (List.take_append_drop _ _).symm
  have hRot : a.rotate i = V ++ U := by
    rw [← List.rotate_mod a i, List.rotate_eq_drop_append_take (Nat.mod_lt _ ha).le]
  have hFour : (List.replicate 4 a).flatten =
      U ++ (List.replicate 3 (V ++ U)).flatten ++ V := by
    rw [hCut]
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
  obtain ⟨P, Q, hMarkerWord⟩ := hInfix
  have hBlock : V ++ U = P ++ marker ++ Q := by
    rw [← hRot]
    exact hMarkerWord.symm
  refine ⟨Q ++ P, ?_⟩
  have hTriple : marker ++ (Q ++ P) ++ marker ++ (Q ++ P) ++ marker <:+:
      (List.replicate 3 (V ++ U)).flatten := by
    refine ⟨P, Q, ?_⟩
    rw [hBlock]
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
  exact hTriple.trans ⟨U, V, hFour.symm⟩

private theorem word_eq_at_power_copies {α : Type*} (W P a S : List α)
    (N start count : ℕ) (hW : W = P ++ (List.replicate N a).flatten ++ S)
    (hInside : start + count ≤ N) :
    W = (P ++ (List.replicate start a).flatten) ++ (List.replicate count a).flatten ++
      ((List.replicate (N - (start + count)) a).flatten ++ S) := by
  have hSplit : (List.replicate N a).flatten =
      (List.replicate start a).flatten ++ (List.replicate count a).flatten ++
        (List.replicate (N - (start + count)) a).flatten := calc
    _ = (List.replicate (start + count + (N - (start + count))) a).flatten :=
      congrArg (fun k => (List.replicate k a).flatten) (Nat.add_sub_of_le hInside).symm
    _ = _ := by simp only [List.replicate_add, List.flatten_append]
  rw [hW, hSplit]
  simp only [List.append_assoc]

section

variable {m n s K : ℕ} {A : FreeGroup (Fin m)}
    {E : Fin K → Fin K → Prop} [DecidableRel E] {lengths : Fin K → ℕ}
    {cores : Fin K → List (Fin m × Bool)} {coreRoots : Fin K → FreeGroup (Fin m)}
    {words : Finset (Fin K) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin K) → Fin K →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin K) → Fin K → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin K) → Fin K → List (Fin m × Bool)}
    {sideCores : Fin K → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin K → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s K A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s K E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (sequence : ℕ → Bool) (interacts : Fin K → Fin K → Prop)
    (allowedLeft allowedRight : Fin K → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s K sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)

omit [DecidableRel E] in
include hSigned hm hn hbound hs hprev in
private theorem signed_mark_cannot_cover_two_copies
    (base : Finset (Fin K)) (j : Fin K)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (P S : List (Fin m × Bool)) (N start : ℕ)
    (hW : (words base).toWord = P ++ (List.replicate N a.toWord).flatten ++ S)
    (hInside : start + 2 ≤ N)
    (hStart : (signedOcc base j).1.length ≤ P.length + start * a.toWord.length) :
    (signedOcc base j).1.length + (signedOcc base j).2.1.length <
      P.length + (start + 2) * a.toWord.length := by
  have hJ := hSigned.side base j
  obtain ⟨J, hFrac⟩ := hJ.fractional
  let spanPrefix := P ++ (List.replicate start a.toWord).flatten
  let span := (List.replicate 2 a.toWord).flatten
  let suffix := (List.replicate (N - (start + 2)) a.toWord).flatten ++ S
  have hWordJ := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp hJ.maximal).2.1
  have h := rank_fractional_occurrence_ends_before_foreign_periodic_span
    m n hm hn hbound s hs hprev a (signedRoots base j) ha hcan hnot hJ.relator 2 J
    (words base) spanPrefix span suffix (signedOcc base j).1 (signedOcc base j).2.1
    (signedOcc base j).2.2
    (word_eq_at_power_copies _ P a.toWord S N start 2 hW hInside) hWordJ
    (List.infix_refl _) (by rw [show span = (List.replicate 2 a.toWord).flatten from rfl,
      PowerRemainder.length_flatten_replicate]) hFrac
    (by simpa only [spanPrefix, List.length_append, PowerRemainder.length_flatten_replicate] using
        hStart)
  simpa only [spanPrefix, span, List.length_append, PowerRemainder.length_flatten_replicate,
    Nat.add_mul, Nat.add_assoc] using h

include hFamily hSigned hm hn hbound hs hprev hPolicy in
private theorem no_interaction_of_four_cycles_at_bounded_gap
    (base : Finset (Fin K))
    (hBase : ∀ j, ((signedOcc base j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths j : ℚ))
    (i j : Fin K) (hij : i ⋖ j)
    (a c : FreeGroup (Fin m)) (ha : 0 < a.toWord.length)
    (hc : c ^ n ∈ relators n s) (hMarker : IsCyclicPowerSubword c a)
    (P S : List (Fin m × Bool)) (N start : ℕ)
    (hW : (words base).toWord = P ++ (List.replicate N a.toWord).flatten ++ S)
    (hInside : start + 4 ≤ N)
    (hBefore : (signedOcc base i).1.length + (signedOcc base i).2.1.length ≤
      P.length + start * a.toWord.length)
    (hAfter : P.length + (start + 4) * a.toWord.length ≤ (signedOcc base j).1.length) :
    ¬interacts i j := by
  have hI := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp
    (hSigned.side base i).maximal).2.1
  have hJ := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp
    (hSigned.side base j).maximal).2.1
  let iEnd := (signedOcc base i).1 ++ (signedOcc base i).2.1
  let jTail := (signedOcc base j).2.1 ++ (signedOcc base j).2.2
  have hIEnd : iEnd <+: (words base).toWord := ⟨(signedOcc base i).2.2, hI.symm⟩
  have hJStart : (signedOcc base j).1 <+: (words base).toWord :=
    ⟨jTail, by simpa only [jTail, List.append_assoc] using hJ.symm⟩
  have hOrder : iEnd.length ≤ (signedOcc base j).1.length := by
    rw [show iEnd.length = (signedOcc base i).1.length + (signedOcc base i).2.1.length from
      List.length_append]
    exact hBefore.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        _).trans hAfter)
  obtain ⟨gap, hGap⟩ := List.prefix_of_prefix_length_le hIEnd hJStart hOrder
  have hGapWord : (words base).toWord = iEnd ++ gap ++ jTail := by
    simpa only [← hGap, jTail, List.append_assoc] using hJ
  have hEndGap : iEnd.length + gap.length = (signedOcc base j).1.length := by
    simpa only [List.length_append] using congrArg List.length hGap
  have hSpan := word_eq_at_power_copies (words base).toWord P a.toWord S N start 4 hW hInside
  have hSub : (List.replicate 4 a.toWord).flatten <:+: gap := by
    apply isInfix_of_literal_interval_containment (words base).toWord
      (P ++ (List.replicate start a.toWord).flatten) (List.replicate 4 a.toWord).flatten
      ((List.replicate (N - (start + 4)) a.toWord).flatten ++ S) iEnd gap jTail hSpan hGapWord
    · simpa only [iEnd, List.length_append, PowerRemainder.length_flatten_replicate] using hBefore
    · rw [hEndGap]
      simpa only [List.length_append, PowerRemainder.length_flatten_replicate, Nat.add_mul,
        Nat.add_assoc] using hAfter
  obtain ⟨between, hGuards⟩ := three_cyclic_markers_in_four_copies a.toWord
    (List.replicate 15 c.toWord).flatten ha ((isCyclicPowerSubword_iff c a).mp hMarker)
  exact rank_no_essential_interaction_of_three_guards_at_bounded_base hFamily hSigned
    hm hn hbound ((Nat.succ_pos 1).trans_le hs) hprev sequence interacts allowedLeft allowedRight
    hPolicy base hBase i j hij gap hGap.symm c c c hc hc hc between between (hGuards.trans hSub)

omit [DecidableRel E] in
include hSigned hm hn hbound hprev in
/-- An eligible signed mark is outside at least one boundary of a tested
power that has no eligible strictly interior occurrence. -/
theorem rank_eligible_signed_mark_at_foreign_power_boundary
    (base : Finset (Fin K)) (j : Fin K)
    (a : FreeGroup (Fin m)) (hcyclic : FreeGroup.IsCyclicallyReduced a.toWord)
    (P S : List (Fin m × Bool)) (N : ℕ)
    (hW : (words base).toWord = P ++ (List.replicate N a.toWord).flatten ++ S)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (a ^ N) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n s ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (hEligible : 78 * lengths j ≤ (signedOcc base j).2.1.length) :
    (signedOcc base j).1.length ≤ P.length ∨
      P.length + N * a.toWord.length ≤
        (signedOcc base j).1.length + (signedOcc base j).2.1.length := by
  by_cases hLeft : (signedOcc base j).1.length ≤ P.length
  · exact Or.inl hLeft
  apply Or.inr
  apply le_of_not_gt
  intro hRight
  have hLocalWord : (a ^ N).toWord = [] ++ (List.replicate N a.toWord).flatten ++ [] := by
    simp only [word_pow_of_cyclicallyReduced a hcyclic N, List.nil_append, List.append_nil]
  have hSide := hSigned.side base j
  obtain ⟨L, R, _, hL, hR, _, _, hMax⟩ :=
    (show IsMaximalRankOccurrence n s (words base) (signedOcc base j).1
      (signedOcc base j).2.1 (signedOcc base j).2.2 from hSide.maximal).in_common_middle
      m n hm hn hbound s hprev (words base) (a ^ N)
      (signedOcc base j).1 (signedOcc base j).2.1 (signedOcc base j).2.2 P S [] []
      (List.replicate N a.toWord).flatten hW hLocalWord (lt_of_not_ge hLeft)
      (by simpa only [PowerRemainder.length_flatten_replicate] using hRight)
  obtain ⟨J, hFrac⟩ := hSide.fractional
  apply hSmall
  exact ⟨L, (signedOcc base j).2.1, R, hL, hR,
    by simpa only [List.nil_append, List.append_nil] using hMax,
    signedRoots base j, J, hSide.relator, hFrac, hSide.period_length.symm ▸ hEligible⟩

include hFamily hSigned hm hn hbound hs hprev hPolicy in
/-- A mark with two linked eligible neighbors lies behind an eligible left
boundary or ahead of an eligible right boundary. Consequently a sole short
processed mark is never internal or the nearest mark on either boundary. -/
theorem rank_linked_mark_has_farther_eligible_boundary
    (base : Finset (Fin K))
    (hBase : ∀ j, ((signedOcc base j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths j : ℚ))
    (i k j : Fin K) (hik : i ⋖ k) (hkj : k ⋖ j)
    (hInteractI : interacts i k) (hInteractJ : interacts k j)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (hc : c ^ n ∈ relators n s) (hMarker : IsCyclicPowerSubword c a)
    (P S : List (Fin m × Bool)) (N : ℕ) (hN : 14 ≤ N)
    (hW : (words base).toWord = P ++ (List.replicate N a.toWord).flatten ++ S)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (a ^ N) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n s ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (hEligibleI : 78 * lengths i ≤ (signedOcc base i).2.1.length)
    (hEligibleJ : 78 * lengths j ≤ (signedOcc base j).2.1.length) :
    (signedOcc base j).1.length ≤ P.length ∨
      P.length + N * a.toWord.length ≤
        (signedOcc base i).1.length + (signedOcc base i).2.1.length := by
  have hI := rank_eligible_signed_mark_at_foreign_power_boundary hSigned hm hn hbound hprev
    base i a hcan.cyclicallyReduced P S N hW hSmall hEligibleI
  have hJ := rank_eligible_signed_mark_at_foreign_power_boundary hSigned hm hn hbound hprev
    base j a hcan.cyclicallyReduced P S N hW hSmall hEligibleJ
  rcases hJ with hJLeft | hJRight
  · exact Or.inl hJLeft
  rcases hI with hILeft | hIRight
  · exfalso
    have hp : 0 < a.toWord.length := List.length_pos_iff.mpr
      (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
    have h2N : 2 ≤ N := (Nat.le_add_right 2 12).trans hN
    have h6N : 6 ≤ N := (Nat.le_add_right 6 8).trans hN
    have hIEnd :=
      signed_mark_cannot_cover_two_copies hSigned hm hn hbound hs hprev base i
        a ha hcan hnot P S N 0 hW h2N (by simpa only [Nat.zero_mul, Nat.add_zero] using hILeft)
    rw [Nat.zero_add] at hIEnd
    have hJStart : P.length + (N - 2) * a.toWord.length < (signedOcc base j).1.length := by
      apply lt_of_not_ge
      intro hStart
      have hN' := Nat.sub_add_cancel h2N
      have h := signed_mark_cannot_cover_two_copies hSigned hm hn hbound hs hprev base j
        a ha hcan hnot P S N (N - 2) hW hN'.le hStart
      rw [hN'] at h
      exact (not_lt_of_ge hJRight) h
    by_cases hKStart : P.length + 6 * a.toWord.length ≤ (signedOcc base k).1.length
    · exact (no_interaction_of_four_cycles_at_bounded_gap hFamily hSigned hm hn hbound hs hprev
        sequence interacts allowedLeft allowedRight hPolicy base hBase i k hik a c hp hc hMarker
        P S N 2 hW h6N hIEnd.le hKStart) hInteractI
    by_cases hKEnd : (signedOcc base k).1.length + (signedOcc base k).2.1.length ≤
        P.length + (N - 6) * a.toWord.length
    · have hLast : (N - 6) + 4 ≤ N - 2 := by
        apply Nat.le_sub_of_add_le
        rw [Nat.add_assoc, Nat.sub_add_cancel h6N]
      have hFinish : P.length + ((N - 6) + 4) * a.toWord.length ≤ (signedOcc base j).1.length :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLast) _).trans hJStart.le
      exact (no_interaction_of_four_cycles_at_bounded_gap hFamily hSigned hm hn hbound hs hprev
        sequence interacts allowedLeft allowedRight hPolicy base hBase k j hkj a c hp hc hMarker
        P S N (N - 6) hW (hLast.trans (Nat.sub_le _ _)) hKEnd hFinish) hInteractJ
    have h8N : 8 ≤ N := (Nat.le_add_right 8 6).trans hN
    have hSpanEnd : P.length + 8 * a.toWord.length ≤
        P.length + (N - 6) * a.toWord.length :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_sub_of_add_le hN)) _
    have h := signed_mark_cannot_cover_two_copies hSigned hm hn hbound hs hprev base k
      a ha hcan hnot P S N 6 hW h8N (lt_of_not_ge hKStart).le
    exact (not_lt_of_ge (hSpanEnd.trans (lt_of_not_ge hKEnd).le)) h
  · exact Or.inr hIRight

include hFamily hSigned hm hn hbound hs hprev hPolicy in
/-- In a tested foreign block with no eligible interior occurrence, a short
processed mark with two linked eligible neighbors is irrelevant to the
nearest left and right processed boundaries. -/
theorem rank_processed_foreign_power_boundaries_eligible
    (base : Finset (Fin K))
    (hBase : ∀ j, ((signedOcc base j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths j : ℚ))
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (hc : c ^ n ∈ relators n s) (hMarker : IsCyclicPowerSubword c a)
    (P S : List (Fin m × Bool)) (N : ℕ) (hN : 14 ≤ N)
    (hW : (words base).toWord = P ++ (List.replicate N a.toWord).flatten ++ S)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (a ^ N) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n s ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (hNeighbors : ∀ k ∈ base, (signedOcc base k).2.1.length < 78 * lengths k →
      ∃ i ∈ base, ∃ j ∈ base, i ⋖ k ∧ k ⋖ j ∧ interacts i k ∧ interacts k j ∧
        78 * lengths i ≤ (signedOcc base i).2.1.length ∧
        78 * lengths j ≤ (signedOcc base j).2.1.length) :
    let onLeft := fun k => (signedOcc base k).1.length ≤ P.length
    let onRight := fun k => P.length + N * a.toWord.length ≤
      (signedOcc base k).1.length + (signedOcc base k).2.1.length
    (∀ k ∈ base, onLeft k ∨ onRight k) ∧
    (∀ i ∈ base, onLeft i → (∀ k ∈ base, onLeft k → k ≤ i) →
      78 * lengths i ≤ (signedOcc base i).2.1.length) ∧
    (∀ j ∈ base, onRight j → (∀ k ∈ base, onRight k → j ≤ k) →
      78 * lengths j ≤ (signedOcc base j).2.1.length) := by
  let onLeft := fun k => (signedOcc base k).1.length ≤ P.length
  let onRight := fun k => P.length + N * a.toWord.length ≤
    (signedOcc base k).1.length + (signedOcc base k).2.1.length
  have hFar (k : Fin K) (hk : k ∈ base)
      (hShort : (signedOcc base k).2.1.length < 78 * lengths k) :
      (∃ j ∈ base, k < j ∧ onLeft j) ∨ (∃ i ∈ base, i < k ∧ onRight i) := by
    obtain ⟨i, hi, j, hj, hik, hkj, hIK, hKJ, hI, hJ⟩ := hNeighbors k hk hShort
    have h := rank_linked_mark_has_farther_eligible_boundary hFamily hSigned hm hn hbound hs hprev
      sequence interacts allowedLeft allowedRight hPolicy base hBase i k j hik hkj hIK hKJ
      a c ha hcan hnot hc hMarker P S N hN hW hSmall hI hJ
    exact h.imp (fun hjLeft => ⟨j, hj, hkj.lt, hjLeft⟩) (fun hiRight => ⟨i, hi, hik.lt, hiRight⟩)
  have hEndOrder (i j : Fin K) (hij : i < j) :
      (signedOcc base i).1.length + (signedOcc base i).2.1.length <
        (signedOcc base j).1.length + (signedOcc base j).2.1.length :=
    IsMaximalRankOccurrence.end_lt_of_start_lt (words base) (signedOcc base i).1 (signedOcc base
        i).2.1 (signedOcc base i).2.2
      (signedOcc base j).1 (signedOcc base j).2.1 (signedOcc base j).2.2
      (hSigned.side base i).maximal (hSigned.side base j).maximal (hSigned.ordered base hij)
  have hNotBoth (k : Fin K) (hL : onLeft k) (hR : onRight k) : False := by
    have h2 : 2 ≤ N := (Nat.le_add_right 2 12).trans hN
    have hEnd := signed_mark_cannot_cover_two_copies hSigned hm hn hbound hs hprev base k
      a ha hcan hnot P S N 0 hW h2 (by simpa only [Nat.zero_mul, Nat.add_zero] using hL)
    rw [Nat.zero_add] at hEnd
    exact (not_lt_of_ge ((Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _).trans hR)) hEnd
  change (∀ k ∈ base, onLeft k ∨ onRight k) ∧
    (∀ i ∈ base, onLeft i → (∀ k ∈ base, onLeft k → k ≤ i) →
      78 * lengths i ≤ (signedOcc base i).2.1.length) ∧
    (∀ j ∈ base, onRight j → (∀ k ∈ base, onRight k → j ≤ k) →
      78 * lengths j ≤ (signedOcc base j).2.1.length)
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    by_cases hEligible : 78 * lengths k ≤ (signedOcc base k).2.1.length
    · exact rank_eligible_signed_mark_at_foreign_power_boundary hSigned hm hn hbound hprev
        base k a hcan.cyclicallyReduced P S N hW hSmall hEligible
    rcases hFar k hk (lt_of_not_ge hEligible) with ⟨j, _, hkj, hJ⟩ | ⟨i, _, hik, hI⟩
    · exact Or.inl ((hSigned.ordered base hkj).le.trans hJ)
    · exact Or.inr (hI.trans (hEndOrder i k hik).le)
  · intro k hk hLeft hNearest
    apply le_of_not_gt
    intro hShort
    rcases hFar k hk hShort with ⟨j, hj, hkj, hJ⟩ | ⟨i, _, hik, hI⟩
    · exact (not_le_of_gt hkj) (hNearest j hj hJ)
    · exact hNotBoth k hLeft (hI.trans (hEndOrder i k hik).le)
  · intro k hk hRight hNearest
    apply le_of_not_gt
    intro hShort
    rcases hFar k hk hShort with ⟨j, _, hkj, hJ⟩ | ⟨i, hi, hik, hI⟩
    · exact hNotBoth k ((hSigned.ordered base hkj).le.trans hJ) hRight
    · exact (not_le_of_gt hik) (hNearest i hi hI)

omit [DecidableRel E] in
include hSigned hm hn hbound hs hprev in
/-- The left and right boundaries of a long foreign factor are strictly ordered. -/
theorem rank_left_boundary_lt_right_at_foreign_power
    (base : Finset (Fin K)) (i j : Fin K)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (P S : List (Fin m × Bool)) (N : ℕ) (hN : 2 ≤ N)
    (hW : (words base).toWord = P ++ (List.replicate N a.toWord).flatten ++ S)
    (hLeft : (signedOcc base i).1.length ≤ P.length)
    (hRight : P.length + N * a.toWord.length ≤
      (signedOcc base j).1.length + (signedOcc base j).2.1.length) :
    i < j := by
  have hStart : P.length < (signedOcc base j).1.length := by
    apply lt_of_not_ge
    intro hBefore
    have hEnd := signed_mark_cannot_cover_two_copies hSigned hm hn hbound hs hprev base j
      a ha hcan hnot P S N 0 hW hN (by simpa only [Nat.zero_mul, Nat.add_zero] using hBefore)
    rw [Nat.zero_add] at hEnd
    exact (not_lt_of_ge ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hN) _).trans hRight)) hEnd
  exact (hSigned.ordered base).lt_iff_lt.mp (hLeft.trans_lt hStart)

end

end BurnsideX.Proof
