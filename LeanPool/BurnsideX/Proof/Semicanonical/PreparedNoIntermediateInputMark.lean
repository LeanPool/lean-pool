/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Order.Interval.Finset.Nat

public import LeanPool.BurnsideX.ART.Word.RepeatedMarkerCut

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedRightCrosserEndProtection

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationTwoGuardPrefixCubes

public import LeanPool.BurnsideX.Proof.Semicanonical.CanonicalRunPreferences

public import LeanPool.BurnsideX.Proof.Semicanonical.ProperPairThreeGuardInteraction
public import LeanPool.BurnsideX.Proof.Semicanonical.TwoMarginalLastWinnerDecision
public import LeanPool.BurnsideX.Proof.Rank.PeriodicMarkerSpan

/-! # The actual last shared label before the input giant

The physical left-only prefix and final corridor are supplied at the same
cut. Three guards close the canonical input's next edge. The actual source
next endpoint is either closed as well, or has a marginal original row.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section PrefixGeometry

variable {m n s Ns : ℕ} {A : FreeGroup (Fin m)}
    {E : Fin Ns → Fin Ns → Prop} [DecidableRel E]
    {lengths : Fin Ns → ℕ} {cores : Fin Ns → List (Fin m × Bool)}
    {coreRoots : Fin Ns → FreeGroup (Fin m)}
    {words : Finset (Fin Ns) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideCores : Fin Ns → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s Ns A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s Ns E lengths words familyOcc
        familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (sequence : ℕ → Bool) (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft allowedRight : Fin Ns → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s Ns sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)

include hFamily hSigned hm hn hbound hs hprev hPolicy in
private theorem no_interaction_after_retained_common_prefix
    (base : Finset (Fin Ns)) (i j : Fin Ns) (hij : i ⋖ j)
    (hBaseLeft : ∀ k ∈ base, k ≤ i)
    (oldPrefix newPrefix tail before after corridor : List (Fin m × Bool))
    (hOldWord : A.toWord = oldPrefix ++ tail)
    (hNewWord : (words base).toWord = newPrefix ++ tail)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s)
    (hOriginalGuard : oldPrefix = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++
      before ++ (List.replicate 15 c.toWord).flatten ++ after)
    (hNextStart : oldPrefix.length ≤ (signedOcc ∅ j).1.length)
    (hNewPrefix : newPrefix = (signedOcc base i).1 ++ (signedOcc base i).2.1 ++ corridor)
    (d e f : FreeGroup (Fin m)) (hd : d ^ n ∈ relators n s)
    (he : e ^ n ∈ relators n s) (hf : f ^ n ∈ relators n s)
    (between₁ between₂ : List (Fin m × Bool))
    (hThree : (List.replicate 15 d.toWord).flatten ++ between₁ ++
      (List.replicate 15 e.toWord).flatten ++ between₂ ++
      (List.replicate 15 f.toWord).flatten <:+: corridor)
    (hUpper : (signedOcc {i} i).2.1.length ≤
      (n - 46) * (signedRoots {i} i).toWord.length) : ¬interacts i j := by
  classical
  have hOldI := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp
    (hSigned.side ∅ i).maximal).2.1
  have hOldJ := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp
    (hSigned.side ∅ j).maximal).2.1
  rw [hFamily.source] at hOldI hOldJ
  obtain ⟨rest, hRest⟩ := List.prefix_of_prefix_length_le
    (show oldPrefix <+: A.toWord from ⟨tail, hOldWord.symm⟩)
    (show (signedOcc ∅ j).1 <+: A.toWord from
      ⟨(signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2,
        by simpa only [List.append_assoc] using hOldJ.symm⟩) hNextStart
  let oldGap := before ++ (List.replicate 15 c.toWord).flatten ++ after ++ rest
  have hGap : (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ oldGap := by
    simpa only [oldGap, hOriginalGuard, List.append_assoc] using hRest.symm
  have hTail : (signedOcc ∅ i).2.2 = oldGap ++ (signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2 := by
    apply List.append_cancel_left (as := (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1)
    simpa only [hGap, List.append_assoc] using hOldI.symm.trans hOldJ
  have hIso : IsRankIsolatedToRight n s (words ∅) (signedOcc ∅ i) (signedOcc ∅ j) :=
    (isRankIsolatedToRight_iff n s _ _ _).mpr
      ⟨(hSigned.side ∅ i).maximal, (hSigned.side ∅ j).maximal,
        oldGap, c, hc, hGap, hTail, before, after ++ rest, by simp only [oldGap, List.append_assoc]⟩
  have hUpperEmpty : (signedOcc ∅ i).2.1.length ≤
      (n - 46) * (signedRoots ∅ i).toWord.length := by
    have h := (hFamily.stage ∅).upper_le_n_sub_fortysix
      (show i ∈ Finset.univ \ (∅ : Finset (Fin Ns)) by simp)
    simpa only [((hSigned.side ∅ i).unprocessed (Finset.notMem_empty i)).1,
      ((hSigned.side ∅ i).unprocessed (Finset.notMem_empty i)).2] using h
  have hBodySingle := rank_signed_right_body_eq_after_bounded_isolated_left_toggle
    hSigned hm hn hbound (by omega) hprev ∅ i j hij.lt hUpperEmpty hIso
  simp only [Finset.notMem_empty, ite_false, Finset.insert_empty] at hBodySingle
  let value := fun U : Finset (Fin Ns) => (signedOcc U j).2.1
  have hFace (U : Finset (Fin Ns)) (_hU : U ⊆ base) (k : Fin Ns)
      (hk : k ∈ base \ U) (hNot : ¬k = i) : value (insert k U) = value U := by
    have hkI : k < i := lt_of_le_of_ne (hBaseLeft k (Finset.mem_sdiff.mp hk).1) hNot
    have hNonedge : ¬E k j := by
      intro hEdge
      rcases (hFamily.graph k j).mp hEdge with hkj | hjk
      · exact (ne_of_lt hkI) (hkj.unique_left hij)
      · exact lt_asymm (lt_trans hkI hij.lt) hjk.lt
    exact ((hSigned.face U k (Finset.mem_sdiff.mp hk).2 j
      (ne_of_gt (lt_trans hkI hij.lt))).noninteracting hNonedge).1
  let pair : Finset (Fin Ns) := if i ∈ base then {i} else ∅
  have hFilter : base.filter (fun k => k = i) = pair := by
    by_cases hi : i ∈ base
    · dsimp only [pair]
      rw [ite_eq_left hi]
      ext k
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨hi, rfl⟩
    · dsimp only [pair]
      rw [ite_eq_right hi]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hData := Finset.mem_filter.mp hk
      exact hi (hData.2 ▸ hData.1)
  have hBody : (signedOcc base j).2.1 = (signedOcc ∅ j).2.1 := by
    have h := finite_subset_locality (fun k : Fin Ns => k = i) base value hFace
      base (Finset.Subset.refl _)
    rw [hFilter] at h
    by_cases hi : i ∈ base
    · simpa only [pair, hi, ite_true, value, hBodySingle] using h
    · simpa only [pair, hi, ite_false, value] using h
  have hRight := (hSigned.right_context_and_cap_eq_empty_of_left_mask j base
    (fun k hk => lt_of_le_of_lt (hBaseLeft k hk) hij.lt)).1
  have hBaseJ := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp
    (hSigned.side base j).maximal).2.1
  have hOldTail : tail = rest ++ (signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2 := by
    apply List.append_cancel_left (as := oldPrefix)
    simpa only [← hRest, List.append_assoc] using hOldWord.symm.trans hOldJ
  have hStart : (signedOcc base j).1 = newPrefix ++ rest := by
    apply List.append_cancel_right (bs := (signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2)
    simpa only [hBody, hRight, hOldTail, List.append_assoc] using hBaseJ.symm.trans hNewWord
  let gap := corridor ++ rest
  have hBaseGap : (signedOcc base j).1 = (signedOcc base i).1 ++ (signedOcc base i).2.1 ++ gap := by
    simpa only [hNewPrefix, gap, List.append_assoc] using hStart
  have hPair : base.filter (fun k => k = i ∨ k = j) = base.filter (fun k => k = i) := by
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hk, hki | hkj⟩
      · exact ⟨hk, hki⟩
      · subst k
        exact False.elim (not_le_of_gt hij.lt (hBaseLeft j hk))
    · rintro ⟨hk, hki⟩
      exact ⟨hk, Or.inl hki⟩
  have hPairGap := (rank_signed_body_gap_iff_at_pair_mask hSigned hFamily.graph base i j hij
      gap).mp hBaseGap
  rw [hPair, hFilter] at hPairGap
  have hUpperI : (signedOcc pair i).2.1.length ≤
      (n - 46) * (signedRoots pair i).toWord.length := by
    by_cases hi : i ∈ base
    · simpa only [pair, hi, ite_true] using hUpper
    · simpa only [pair, hi, ite_false] using hUpperEmpty
  have hUpperJ : (signedOcc pair j).2.1.length ≤
      (n - 46) * (signedRoots pair j).toWord.length := by
    have hj : j ∉ pair := by
      by_cases hi : i ∈ base
      · simpa only [pair, hi, ite_true, Finset.mem_singleton] using ne_of_gt hij.lt
      · simp [pair, hi]
    have h := (hFamily.stage pair).upper_le_n_sub_fortysix
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩)
    simpa only [((hSigned.side pair j).unprocessed hj).1,
      ((hSigned.side pair j).unprocessed hj).2] using h
  have hPairSubset : pair ⊆ {i, j} := by
    by_cases hi : i ∈ base <;> simp [pair, hi]
  exact rank_no_essential_interaction_of_three_guards_at_proper_pair_corner
    hFamily hSigned hm hn hbound (by omega) hprev sequence interacts allowedLeft allowedRight
        hPolicy
    pair i j hij hPairSubset hUpperI hUpperJ gap hPairGap d e f hd he hf between₁ between₂
      (hThree.trans ⟨[], rest, by simp only [gap, List.nil_append]⟩)

include hSigned hm hn hbound hs hprev in
omit [DecidableRel E] in
private theorem short_signed_side_through_interior_power_cut
    (T : Finset (Fin Ns)) (k : Fin Ns) (newPrefix : List (Fin m × Bool))
    (hFinalStart : (signedOcc T k).1.length ≤ newPrefix.length)
    (hFinalEnd : newPrefix.length ≤ (signedOcc T k).1.length + (signedOcc T k).2.1.length)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (P Q : List (Fin m × Bool)) (N : ℕ) (hN : 4 ≤ N)
    (hPower : (words T).toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (hLeftRoom : P.length + 2 * a.toWord.length < newPrefix.length)
    (hRightRoom : newPrefix.length < P.length + (N - 2) * a.toWord.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (FreeGroup.mk (List.replicate N a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n s ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length)) :
    (signedOcc T k).2.1.length < 78 * (signedRoots T k).toWord.length := by
  obtain ⟨J, hPeriod⟩ := (hSigned.side T k).fractional
  have hMarkWord := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp
    (hSigned.side T k).maximal).2.1
  have hFirst : (words T).toWord = P ++ (List.replicate 2 a.toWord).flatten ++
      ((List.replicate (N - 2) a.toWord).flatten ++ Q) := by
    rw [hPower]
    conv_lhs => rw [show N = 2 + (N - 2) by omega, List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hLast : (words T).toWord = (P ++ (List.replicate (N - 2) a.toWord).flatten) ++
      (List.replicate 2 a.toWord).flatten ++ Q := by
    rw [hPower]
    conv_lhs => rw [show N = (N - 2) + 2 by omega, List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hInsideStart : P.length < (signedOcc T k).1.length := by
    by_contra hNot
    have hEnd := rank_fractional_occurrence_ends_before_foreign_periodic_span
      m n hm hn hbound s hs hprev a (signedRoots T k) ha hcan hnot
      (hSigned.side T k).relator 2 J (words T) P
      (List.replicate 2 a.toWord).flatten ((List.replicate (N - 2) a.toWord).flatten ++ Q)
      (signedOcc T k).1 (signedOcc T k).2.1 (signedOcc T k).2.2 hFirst hMarkWord
      (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate]) hPeriod (by omega)
    simp only [PowerRemainder.length_flatten_replicate] at hEnd
    omega
  have hInsideEnd : (signedOcc T k).1.length + (signedOcc T k).2.1.length <
      P.length + (List.replicate N a.toWord).flatten.length := by
    by_contra hNot
    have hBegin := rank_fractional_occurrence_starts_after_foreign_periodic_span
      m n hm hn hbound s hs hprev a (signedRoots T k) ha hcan hnot
      (hSigned.side T k).relator 2 J (words T)
      (P ++ (List.replicate (N - 2) a.toWord).flatten) (List.replicate 2 a.toWord).flatten Q
      (signedOcc T k).1 (signedOcc T k).2.1 (signedOcc T k).2.2 hLast hMarkWord
      (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate]) hPeriod
      (by have hSplit : (N - 2) * a.toWord.length + 2 * a.toWord.length = N * a.toWord.length := by
            rw [← Nat.add_mul, show N - 2 + 2 = N by omega]
          have hBound : P.length + N * a.toWord.length ≤
              (signedOcc T k).1.length + (signedOcc T k).2.1.length := by
            simpa only [PowerRemainder.length_flatten_replicate] using le_of_not_gt hNot
          simp only [List.length_append, PowerRemainder.length_flatten_replicate]
          omega)
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hBegin
    omega
  have hWord : (FreeGroup.mk (List.replicate N a.toWord).flatten).toWord =
      (List.replicate N a.toWord).flatten := by
    rw [FreeGroup.toWord_mk, (hcan.cyclicallyReduced.flatten_replicate N).isReduced.reduce_eq]
  have hLength : (signedOcc T k).2.1.length < 78 * lengths k := by
    by_contra hNot
    obtain ⟨L, R, _hRelative, hL, hR, _hLeft, _hRight, hMax⟩ :=
      (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hSigned.side T k).maximal).in_common_middle
          m n hm hn hbound s hprev
        (words T) (FreeGroup.mk (List.replicate N a.toWord).flatten)
        (signedOcc T k).1 (signedOcc T k).2.1 (signedOcc T k).2.2
        P Q [] [] (List.replicate N a.toWord).flatten hPower
        (by simpa only [List.nil_append, List.append_nil] using hWord) hInsideStart hInsideEnd
    apply hSmall
    refine ⟨L, (signedOcc T k).2.1, R, hL, hR, ?_, signedRoots T k, J,
      (hSigned.side T k).relator, hPeriod, ?_⟩
    · simpa only [List.nil_append, List.append_nil] using hMax
    · rw [(hSigned.side T k).period_length]
      omega
  simpa only [(hSigned.side T k).period_length] using hLength

end PrefixGeometry

section ActualLast

variable {m n r N M : ℕ} {A B : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool}
    {corners : Fin N → Bool → Finset (Fin N)}
    {otherLengths : Fin M → ℕ}
    {otherCores : Fin M → List (Fin m × Bool)} {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {otherInteracts : Fin M → Fin M → Prop}
    {otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop}
    {otherMinimum : Fin M → Bool → Bool × Bool}
    {otherCorners : Fin M → Bool → Finset (Fin M)}
    {choice otherChoice : ℕ → Bool}
    {hRun : RankWinnerRunHypotheses m n (r + 1) N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice}
    {hOtherRun : RankWinnerRunHypotheses m n (r + 1) M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice}

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (i : Fin N)
    (hKN : i.val + 1 ≤ N) (hKM : i.val + 1 ≤ M) (hNextM : i.val + 1 < M)
    (hCube : ∀ S : Finset (Fin (i.val + 1)), ∀ k : Fin (i.val + 1),
      (signedOcc (S.image (Fin.castLE hKN)) (Fin.castLE hKN k)).1 =
          (otherSignedOcc (S.image (Fin.castLE hKM)) (Fin.castLE hKM k)).1 ∧
      (signedOcc (S.image (Fin.castLE hKN)) (Fin.castLE hKN k)).2.1 =
          (otherSignedOcc (S.image (Fin.castLE hKM)) (Fin.castLE hKM k)).2.1 ∧
      signedRoots (S.image (Fin.castLE hKN)) (Fin.castLE hKN k) =
          otherSignedRoots (S.image (Fin.castLE hKM)) (Fin.castLE hKM k))
    (S : Finset (Fin (i.val + 1)))
    (T : Finset (Fin N)) (hSubset : S.image (Fin.castLE hKN) ⊆ T)
    (hLater : ∀ k ∈ T, k ∉ S.image (Fin.castLE hKN) → i < k)
    (oldPrefix newPrefix sourceTail inputTail before after corridor : List (Fin m × Bool))
    (hInputWord : B.toWord = oldPrefix ++ inputTail)
    (hLeftSourceWord : (words (S.image (Fin.castLE hKN))).toWord = newPrefix ++ sourceTail)
    (hLeftInputWord : (otherWords (S.image (Fin.castLE hKM))).toWord = newPrefix ++ inputTail)
    (hRetained : newPrefix <+: (words T).toWord)
    (hNewPrefix : newPrefix = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ corridor)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n (r + 1))
    (hSourceGuard : oldPrefix = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++
      before ++ (List.replicate 15 c.toWord).flatten ++ after)
    (hInputGiant : oldPrefix.length ≤ (otherSignedOcc ∅ ⟨i.val + 1, hNextM⟩).1.length)
    (d e f : FreeGroup (Fin m)) (hd : d ^ n ∈ relators n (r + 1))
    (he : e ^ n ∈ relators n (r + 1)) (hf : f ^ n ∈ relators n (r + 1))
    (between₁ between₂ : List (Fin m × Bool))
    (hThree : (List.replicate 15 d.toWord).flatten ++ between₁ ++
      (List.replicate 15 e.toWord).flatten ++ between₂ ++
      (List.replicate 15 f.toWord).flatten <:+: corridor)
    (hFinalBound : ∀ k, ((signedOcc T k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hProcessedLong : ∀ k ∈ T, i ⋖ k →
      78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length)
    (hNextEnd : ∀ k : Fin N, i ⋖ k →
      newPrefix.length ≤ (signedOcc T k).1.length + (signedOcc T k).2.1.length)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q))
    (P Q : List (Fin m × Bool)) (Npow : ℕ) (hNpow : 4 ≤ Npow)
    (hPower : (words T).toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (hLeftRoom : P.length + 2 * a.toWord.length < newPrefix.length)
    (hRightRoom : newPrefix.length < P.length + (Npow - 2) * a.toWord.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate Npow a.toWord).flatten) L u
          R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))

include hRun hOtherRun hm hn hbound hr hprev i hKN hKM hNextM hCube S T hSubset hLater oldPrefix
    newPrefix sourceTail inputTail before after corridor hInputWord hLeftSourceWord
    hLeftInputWord hRetained hNewPrefix c hc hSourceGuard hInputGiant d e f hd he hf between₁
    between₂ hThree hFinalBound hProcessedLong hNextEnd a ha hcan hnot P Q Npow hNpow hPower
    hLeftRoom hRightRoom hSmall in
theorem rank_all_prefix_choices_eq_before_input_giant_at_retained_three_guards : ∀ j : Fin
            (i.val + 1), choice j.val = otherChoice j.val := by
  classical
  let last : Fin (i.val + 1) := Fin.last i.val
  let base := S.image (Fin.castLE hKN)
  let otherBase := S.image (Fin.castLE hKM)
  let newI := Fin.castLE hKM last
  let giant : Fin M := ⟨i.val + 1, hNextM⟩
  have hIndex : Fin.castLE hKN last = i := Fin.ext rfl
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hBaseBefore (k : Fin N) (hk : k ∈ base) : k ≤ i := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hk
    exact Nat.le_of_lt_succ q.isLt
  have hOtherBaseBefore (k : Fin M) (hk : k ∈ otherBase) : k ≤ newI := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hk
    exact Nat.le_of_lt_succ q.isLt
  have hdPositive : 0 < d.toWord.length := List.length_pos_iff.mpr (fun heq =>
    (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) d hd).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp heq))
  have hCorridorPositive : 0 < corridor.length := by
    have hThreeLength := hThree.length_le
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hThreeLength
    omega
  have hInside : (signedOcc T i).1.length + (signedOcc T i).2.1.length < newPrefix.length := by
    simp only [hNewPrefix, List.length_append]
    omega
  have hLeftEq : (signedOcc T i).1 = (signedOcc base i).1 := by
    let value := fun U : Finset (Fin N) => (signedOcc U i).1
    have hFace (U : Finset (Fin N)) (_hU : U ⊆ T) (k : Fin N)
        (hk : k ∈ T \ U) (hNot : ¬k ≤ i) : value (insert k U) = value U :=
      ((hRun.signed.face U k (Finset.mem_sdiff.mp hk).2 i
        (ne_of_lt (lt_of_not_ge hNot))).before_context (lt_of_not_ge hNot)).1
    have hFilter : T.filter (fun k => k ≤ i) = base := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hk, hki⟩
        by_contra hNot
        exact not_lt_of_ge hki (hLater k hk hNot)
      · intro hk
        exact ⟨hSubset hk, hBaseBefore k hk⟩
    have h := finite_subset_locality (fun k : Fin N => k ≤ i) T value hFace T (Finset.Subset.refl _)
    simpa only [hFilter, value] using h
  have hRetainedSaved := hRetained
  obtain ⟨finalTail, hFinalTail⟩ := hRetained
  obtain ⟨rest, _hRest, _hCut, _hOldTail, hTransferred⟩ :=
    exists_maximalRankOccurrence_in_common_prefix m n hm hn hbound (r + 1) hCore
      (words T) (words base) newPrefix finalTail sourceTail
      (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2
      hFinalTail.symm hLeftSourceWord (hRun.signed.side T i).maximal hInside
  have hActual := (hRun.signed.side base i).maximal
  have hSame := hTransferred.eq_of_same_start (words base)
    (signedOcc T i).1 (signedOcc T i).2.1 (rest ++ sourceTail)
    (signedOcc base i).1 (signedOcc base i).2.1 (signedOcc base i).2.2 hActual
      (congrArg List.length hLeftEq)
  have hBaseCube := hCube S last
  change (signedOcc base (Fin.castLE hKN last)).1 = (otherSignedOcc otherBase newI).1 ∧
    (signedOcc base (Fin.castLE hKN last)).2.1 = (otherSignedOcc otherBase newI).2.1 ∧
    signedRoots base (Fin.castLE hKN last) = otherSignedRoots otherBase newI at hBaseCube
  rw [hIndex] at hBaseCube
  have hNewPrefixOther : newPrefix =
      (otherSignedOcc otherBase newI).1 ++ (otherSignedOcc otherBase newI).2.1 ++ corridor := by
    simpa only [hLeftEq, hSame.2.1, hBaseCube.1, hBaseCube.2.1] using hNewPrefix
  have hEmpty := hCube ∅ last
  simp only [Finset.image_empty] at hEmpty
  rw [hIndex] at hEmpty
  have hGuardOther : oldPrefix = (otherSignedOcc ∅ newI).1 ++ (otherSignedOcc ∅ newI).2.1 ++
      before ++ (List.replicate 15 c.toWord).flatten ++ after := by
    simpa only [hEmpty.1, hEmpty.2.1] using hSourceGuard
  have hSingle := hCube {last} last
  simp only [Finset.image_singleton] at hSingle
  rw [hIndex] at hSingle
  have hZero : ((signedOcc ∅ i).2.1.length : ℚ) / (lengths i : ℚ) =
      cost i false false false := by
    simpa using rank_certification_measure_of_choice hRun.tables (fun _ => false) i
  have hOriginalLong : 78 * lengths i ≤ (signedOcc ∅ i).2.1.length := by
    simpa only [((hRun.signed.side ∅ i).unprocessed (Finset.notMem_empty i)).1]
      using (hRun.family.original_bounds i).1
  have hZeroLower : 78 ≤ cost i false false false := by
    rw [← hZero]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos i))).mpr
    exact_mod_cast hOriginalLong
  have hTrueRow := hRun.tables.represents i true ∅ false false (Finset.empty_subset _)
    (by intro k hk; simp) (by intro k hk; simp)
  change ((signedOcc {i} i).2.1.length : ℚ) / (lengths i : ℚ) = cost i false true false at hTrueRow
  have hBudget := (hRun.tables.complement_budget i false false).2
  have hTrueUpper : cost i false true false < (n : ℚ) - 48 := by
    linarith only [hBudget, hZeroLower]
  rw [← hTrueRow] at hTrueUpper
  have hNat : ((n - 48 : ℕ) : ℚ) = (n : ℚ) - 48 := by
    rw [Nat.cast_sub (by omega : 48 ≤ n)]
    norm_num
  rw [← hNat] at hTrueUpper
  have hMul := (div_lt_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos i))).mp hTrueUpper
  have hLength : (signedOcc {i} i).2.1.length < (n - 48) * lengths i := by
    exact_mod_cast hMul
  have hUpperSingle : (signedOcc {i} i).2.1.length ≤
      (n - 46) * (signedRoots {i} i).toWord.length := by
    rw [(hRun.signed.side {i} i).period_length]
    exact hLength.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hUpperOther : (otherSignedOcc {newI} newI).2.1.length ≤
      (n - 46) * (otherSignedRoots {newI} newI).toWord.length := by
    simpa only [hSingle.2.1, hSingle.2.2] using hUpperSingle
  have hCoverOther : newI ⋖ giant := by
    apply Fin.covBy_iff.mpr
    apply Nat.covBy_iff_add_one_eq.mpr
    rfl
  have hClosedOtherPair := no_interaction_after_retained_common_prefix
    (hFamily := hOtherRun.family) (hSigned := hOtherRun.signed)
    (hm := hm) (hn := hn) (hbound := hbound) (hs := by omega) (hprev := hCore)
    (sequence := rankCertificationSequence) (interacts := otherInteracts)
    (allowedLeft := otherAllowedLeft) (allowedRight := otherAllowedRight)
        (hPolicy := hOtherRun.policy)
    otherBase newI giant hCoverOther hOtherBaseBefore
    oldPrefix newPrefix inputTail before after corridor hInputWord hLeftInputWord c hc
    hGuardOther hInputGiant hNewPrefixOther d e f hd he hf between₁ between₂ hThree hUpperOther
  have hClosedOther : ∀ k l : Fin M, k ⋖ l → k.val < i.val + 1 → i.val + 1 ≤ l.val →
      ¬otherInteracts k l := by
    intro k l hkl hk hl
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hkl)
    have hkEq : k = newI := Fin.ext (by
      change k.val + 1 = l.val at hStep
      dsimp [newI, last]
      omega)
    have hlEq : l = giant := Fin.ext (by change k.val + 1 = l.val at hStep; dsimp [giant]; omega)
    simpa only [hkEq, hlEq] using hClosedOtherPair
  have hSourceAlternative :
      (∀ k l : Fin N, k ⋖ l → k.val < i.val + 1 → i.val + 1 ≤ l.val → ¬interacts k l) ∨
      ∃ hNext : i.val + 1 < N, ∃ l q, cost ⟨i.val + 1, hNext⟩ l false q < 78 := by
    by_cases hNext : i.val + 1 < N
    · let next : Fin N := ⟨i.val + 1, hNext⟩
      have hCover : i ⋖ next := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
      by_cases hShort : (signedOcc T next).2.1.length < 78 * (signedRoots T next).toWord.length
      · have hNotSelected : next ∉ T := fun h => not_lt_of_ge (hProcessedLong next h hCover) hShort
        obtain ⟨l, q, hRow⟩ := hRun.tables.exists_row_at_corner T next
        simp only [ite_eq_right hNotSelected] at hRow
        apply Or.inr
        refine ⟨hNext, l, q, ?_⟩
        change cost next l false q < 78
        rw [← hRow]
        apply (div_lt_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos next))).mpr
        rw [← (hRun.signed.side T next).period_length]
        exact_mod_cast hShort
      · have hStart : newPrefix.length < (signedOcc T next).1.length := by
          by_contra hNot
          have hSmallSide := short_signed_side_through_interior_power_cut
            (hSigned := hRun.signed) hm hn hbound (by omega) hCore T next newPrefix
            (by omega) (hNextEnd next hCover) a ha
            (by simpa only [Nat.add_sub_cancel] using hcan) hnot P Q Npow hNpow hPower
            hLeftRoom hRightRoom hSmall
          exact hShort hSmallSide
        have hNextWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
          (hRun.signed.side T next).maximal).2.1
        obtain ⟨rest, hRest⟩ := List.prefix_of_prefix_length_le hRetainedSaved
          (show (signedOcc T next).1 <+: (words T).toWord from
            ⟨(signedOcc T next).2.1 ++ (signedOcc T next).2.2,
              by simpa only [List.append_assoc] using hNextWord.symm⟩) hStart.le
        let gap := corridor ++ rest
        have hGap : (signedOcc T next).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ gap := by
          simpa only [hNewPrefix, gap, List.append_assoc] using hRest.symm
        have hClosedPair := rank_no_essential_interaction_of_three_guards_at_bounded_base
          hRun.family hRun.signed hm hn hbound (by omega) hCore rankCertificationSequence
          interacts allowedLeft allowedRight hRun.policy T hFinalBound i next hCover gap hGap
          d e f hd he hf between₁ between₂ (hThree.trans ⟨[], rest, by simp only [gap,
              List.nil_append]⟩)
        apply Or.inl
        intro k l hkl hk hl
        have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hkl)
        have hkEq : k = i := Fin.ext (by change k.val + 1 = l.val at hStep; omega)
        have hlEq : l = next := Fin.ext (by change k.val + 1 = l.val at hStep; dsimp [next]; omega)
        simpa only [hkEq, hlEq] using hClosedPair
    · apply Or.inl
      intro k l hkl hk hl
      have := l.isLt
      omega
  rcases hSourceAlternative with hClosed | ⟨hNext, hMarginal⟩
  · exact rank_winner_choices_eq_of_matching_closed_prefix m n hm hn hbound (r + 1)
      (by omega) triangles hprev A B N M lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hRun hOtherRun
      hKN hKM hCube hClosed hClosedOther
  · exact rank_winner_choices_eq_before_marginal_neighbor m n hm hn hbound (r + 1)
      (by omega) triangles hprev A B N M lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hRun hOtherRun
      hKN hKM hCube hNext hMarginal hClosedOther

end

include hRun hOtherRun in
theorem rank_all_prefix_choices_eq_before_input_giant_from_actual_nearest_pair
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (i : Fin N)
    (hKN : i.val + 1 ≤ N) (hKM : i.val + 1 ≤ M) (hNextM : i.val + 1 < M)
    (hCube : ∀ S : Finset (Fin (i.val + 1)), ∀ k : Fin (i.val + 1),
      (signedOcc (S.image (Fin.castLE hKN)) (Fin.castLE hKN k)).1 =
          (otherSignedOcc (S.image (Fin.castLE hKM)) (Fin.castLE hKM k)).1 ∧
      (signedOcc (S.image (Fin.castLE hKN)) (Fin.castLE hKN k)).2.1 =
          (otherSignedOcc (S.image (Fin.castLE hKM)) (Fin.castLE hKM k)).2.1 ∧
      signedRoots (S.image (Fin.castLE hKN)) (Fin.castLE hKN k) =
          otherSignedRoots (S.image (Fin.castLE hKM)) (Fin.castLE hKM k))
    (S : Finset (Fin (i.val + 1)))
    (T : Finset (Fin N)) (hSubset : S.image (Fin.castLE hKN) ⊆ T)
    (hLater : ∀ k ∈ T, k ∉ S.image (Fin.castLE hKN) → i < k)
    (oldPrefix newPrefix sourceTail inputTail before after corridor : List (Fin m × Bool))
    (hSourceWord : A.toWord = oldPrefix ++ sourceTail)
    (hInputWord : B.toWord = oldPrefix ++ inputTail)
    (hLeftSourceWord : (words (S.image (Fin.castLE hKN))).toWord = newPrefix ++ sourceTail)
    (hLeftInputWord : (otherWords (S.image (Fin.castLE hKM))).toWord = newPrefix ++ inputTail)
    (hRetained : newPrefix <+: (words T).toWord)
    (hNewPrefix : newPrefix = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ corridor)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n (r + 1))
    (hSourceGuard : oldPrefix = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++
      before ++ (List.replicate 15 c.toWord).flatten ++ after)
    (hInputGiant : oldPrefix.length ≤ (otherSignedOcc ∅ ⟨i.val + 1, hNextM⟩).1.length)
    (d e f : FreeGroup (Fin m)) (hd : d ^ n ∈ relators n (r + 1))
    (he : e ^ n ∈ relators n (r + 1)) (hf : f ^ n ∈ relators n (r + 1))
    (between₁ between₂ : List (Fin m × Bool))
    (hThree : (List.replicate 15 d.toWord).flatten ++ between₁ ++
      (List.replicate 15 e.toWord).flatten ++ between₂ ++
      (List.replicate 15 f.toWord).flatten <:+: corridor)
    (hFinalBound : ∀ k, ((signedOcc T k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hProcessedLong : ∀ k ∈ T, i ⋖ k →
      78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length)
    (right : Fin N) (hRight : i < right)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ right ≤ k)
    (hRightStart : newPrefix.length ≤ (signedOcc T right).1.length)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q))
    (P Q : List (Fin m × Bool)) (Npow : ℕ) (hNpow : 4 ≤ Npow)
    (hPower : (words T).toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (hLeftRoom : P.length + 2 * a.toWord.length < newPrefix.length)
    (hRightRoom : newPrefix.length < P.length + (Npow - 2) * a.toWord.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate Npow a.toWord).flatten) L u
          R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length)) : ∀ j : Fin
            (i.val + 1), choice j.val = otherChoice j.val := by
  classical
  let last : Fin (i.val + 1) := Fin.last i.val
  let newI := Fin.castLE hKM last
  let giant : Fin M := ⟨i.val + 1, hNextM⟩
  let base := S.image (Fin.castLE hKN)
  have hIndex : Fin.castLE hKN last = i := Fin.ext rfl
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hEmpty := hCube ∅ last
  simp only [Finset.image_empty] at hEmpty
  rw [hIndex] at hEmpty
  have hOldI := (hRun.signed.side ∅ i).unprocessed (Finset.notMem_empty i)
  have hNewI := (hOtherRun.signed.side ∅ newI).unprocessed (Finset.notMem_empty newI)
  have hStartsI : (otherFamilyOcc ∅ newI).1 = (familyOcc ∅ i).1 := by
    have hEq := hEmpty.1.symm
    change (otherSignedOcc ∅ newI).1 = (signedOcc ∅ i).1 at hEq
    simpa only [hOldI.1, hNewI.1] using hEq
  have hGiantStart : oldPrefix.length ≤ (otherFamilyOcc ∅ giant).1.length := by
    have h := (hOtherRun.signed.side ∅ giant).unprocessed (Finset.notMem_empty giant)
    simpa only [giant, h.1] using hInputGiant
  have hOldNextEnd (k : Fin N) (hik : i ⋖ k) :
      oldPrefix.length < (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length := by
    by_contra hNot
    have hWhole : (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ oldPrefix.length := by
        omega
    have hActive : k ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
    have hMax : IsMaximalRankOccurrence n (r + 1) A
        (familyOcc ∅ k).1 (familyOcc ∅ k).2.1 (familyOcc ∅ k).2.2 := by
      simpa only [hRun.family.source] using (hRun.family.stage ∅).maximal k hActive
    obtain ⟨J, hPeriod⟩ := (hRun.family.stage ∅).fractional k hActive
    have hb := (hRun.family.stage ∅).relator k hActive
    have hLong : 78 * (familyRoots ∅ k).toWord.length ≤ (familyOcc ∅ k).2.1.length := by
      simpa only [(hRun.family.stage ∅).period_length k hActive] using
          (hRun.family.original_bounds k).1
    have hWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hMax).2.1
    have hPrefix : (familyOcc ∅ k).1 ++ (familyOcc ∅ k).2.1 <+: A.toWord :=
      ⟨(familyOcc ∅ k).2.2, by simpa only [List.append_assoc] using hWord.symm⟩
    obtain ⟨rest, hRest⟩ := List.prefix_of_prefix_length_le hPrefix
      (show oldPrefix <+: A.toWord from ⟨sourceTail, hSourceWord.symm⟩)
      (by simpa only [List.length_append] using hWhole)
    have hInputAtK : B.toWord = (familyOcc ∅ k).1 ++ (familyOcc ∅ k).2.1 ++
        (rest ++ inputTail) := by
      simpa only [← hRest, List.append_assoc] using hInputWord
    obtain ⟨body, tailB, Kbody, hMaxB, hPeriodB, hContains⟩ :=
      exists_maximal_rank_occurrence_of_long_prefix_at_same_left_letter
        m n hm hn hbound (r + 1) (by omega) hCore A B
        (familyOcc ∅ k).1 (familyOcc ∅ k).2.1 (familyOcc ∅ k).2.2 (familyOcc ∅ k).2.1
        (familyOcc ∅ k).1 (rest ++ inputTail) hMax (familyRoots ∅ k) hb J hPeriod
        (List.prefix_refl _) (by omega) rfl hInputAtK
    have hMember : ((familyOcc ∅ k).1, body, tailB) ∈ Set.range (otherFamilyOcc ∅) := by
      rw [hOtherRun.family.complete]
      exact ⟨hMaxB, familyRoots ∅ k, hb, Kbody, hPeriodB, hLong.trans hContains.length_le⟩
    obtain ⟨l, hLabel⟩ := hMember
    have hLeftL : (otherFamilyOcc ∅ l).1 = (familyOcc ∅ k).1 := congrArg (fun t => t.1) hLabel
    have hBodyPositive : 0 < (familyOcc ∅ k).2.1.length := by
      have hLow := (hRun.family.original_bounds k).1
      have hPos := hRun.tables.period_pos k
      omega
    have hStartBefore : (familyOcc ∅ k).1.length < oldPrefix.length := by omega
    have hSourceOrder := hRun.family.ordered hik.lt
    have hBeforeL : newI < l := by
      by_contra hNot
      have hOrder := hOtherRun.family.ordered.monotone (show l ≤ newI by omega)
      rw [hLeftL, hStartsI] at hOrder
      change (familyOcc ∅ i).1.length < (familyOcc ∅ k).1.length at hSourceOrder
      omega
    have hAfterL : l < giant := by
      by_contra hNot
      have hOrder := hOtherRun.family.ordered.monotone (show giant ≤ l by omega)
      rw [hLeftL] at hOrder
      omega
    change i.val < l.val at hBeforeL
    change l.val < i.val + 1 at hAfterL
    omega
  have hNextEnd (k : Fin N) (hik : i ⋖ k) :
      newPrefix.length ≤ (signedOcc T k).1.length + (signedOcc T k).2.1.length := by
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
    change i.val + 1 = k.val at hStep
    have hKRight : k ≤ right := by
      change k.val ≤ right.val
      change i.val < right.val at hRight
      omega
    by_cases hEq : k = right
    · subst k
      omega
    · have hkRight : k < right := lt_of_le_of_ne hKRight hEq
      have hkNot : k ∉ T := by
        intro hk
        rcases hNoInterior k hk with hki | hjk
        · exact not_le_of_gt hik.lt hki
        · exact not_le_of_gt hkRight hjk
      have hBaseBefore (v : Fin N) (hv : v ∈ base) : v < k := by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
        change q.val < k.val
        have := q.isLt
        omega
      have hNewAfter (v : Fin N) (hv : v ∈ T) (hvBase : v ∉ base) : k < v := by
        have hvi := hLater v hv hvBase
        have hneq : v ≠ k := fun h => hkNot (h ▸ hv)
        change i.val < v.val at hvi
        change k.val < v.val
        have hneqVal : v.val ≠ k.val := fun h => hneq (Fin.ext h)
        omega
      exact rank_original_right_crosser_reaches_retained_prefix_at_winner_mask
        (hRun := hRun) hm hn hbound hCore base T k hSubset hBaseBefore hNewAfter
        oldPrefix newPrefix sourceTail hSourceWord hLeftSourceWord hRetained (hOldNextEnd k hik).le
  exact rank_all_prefix_choices_eq_before_input_giant_at_retained_three_guards
    (hRun := hRun) (hOtherRun := hOtherRun) hm hn hbound hr hprev i
    hKN hKM hNextM hCube S T hSubset hLater
    oldPrefix newPrefix sourceTail inputTail before after corridor hInputWord
    hLeftSourceWord hLeftInputWord hRetained hNewPrefix c hc hSourceGuard hInputGiant
    d e f hd he hf between₁ between₂ hThree hFinalBound hProcessedLong hNextEnd
    a ha hcan hnot P Q Npow hNpow hPower hLeftRoom hRightRoom hSmall

include hRun hOtherRun in
theorem rank_exists_first_intermediate_input_label_before_giant
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (i : Fin N)
    (hKN : i.val + 1 ≤ N) (hKM : i.val + 1 ≤ M)
    (giant : Fin M)
    (hCube : ∀ S : Finset (Fin (i.val + 1)), ∀ k : Fin (i.val + 1),
      (signedOcc (S.image (Fin.castLE hKN)) (Fin.castLE hKN k)).1 =
          (otherSignedOcc (S.image (Fin.castLE hKM)) (Fin.castLE hKM k)).1 ∧
      (signedOcc (S.image (Fin.castLE hKN)) (Fin.castLE hKN k)).2.1 =
          (otherSignedOcc (S.image (Fin.castLE hKM)) (Fin.castLE hKM k)).2.1 ∧
      signedRoots (S.image (Fin.castLE hKN)) (Fin.castLE hKN k) =
          otherSignedRoots (S.image (Fin.castLE hKM)) (Fin.castLE hKM k))
    (S : Finset (Fin (i.val + 1)))
    (T : Finset (Fin N)) (hSubset : S.image (Fin.castLE hKN) ⊆ T)
    (hLater : ∀ k ∈ T, k ∉ S.image (Fin.castLE hKN) → i < k)
    (oldPrefix newPrefix sourceTail inputTail before after corridor : List (Fin m × Bool))
    (hSourceWord : A.toWord = oldPrefix ++ sourceTail)
    (hInputWord : B.toWord = oldPrefix ++ inputTail)
    (hLeftSourceWord : (words (S.image (Fin.castLE hKN))).toWord = newPrefix ++ sourceTail)
    (hLeftInputWord : (otherWords (S.image (Fin.castLE hKM))).toWord = newPrefix ++ inputTail)
    (hRetained : newPrefix <+: (words T).toWord)
    (hNewPrefix : newPrefix = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ corridor)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n (r + 1))
    (hSourceGuard : oldPrefix = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++
      before ++ (List.replicate 15 c.toWord).flatten ++ after)
    (hInputGiant : oldPrefix.length ≤ (otherSignedOcc ∅ giant).1.length)
    (d e f : FreeGroup (Fin m)) (hd : d ^ n ∈ relators n (r + 1))
    (he : e ^ n ∈ relators n (r + 1)) (hf : f ^ n ∈ relators n (r + 1))
    (between₁ between₂ : List (Fin m × Bool))
    (hThree : (List.replicate 15 d.toWord).flatten ++ between₁ ++
      (List.replicate 15 e.toWord).flatten ++ between₂ ++
      (List.replicate 15 f.toWord).flatten <:+: corridor)
    (hFinalBound : ∀ k, ((signedOcc T k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hProcessedLong : ∀ k ∈ T, i ⋖ k →
      78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length)
    (right : Fin N) (hRight : i < right)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ right ≤ k)
    (hRightStart : newPrefix.length ≤ (signedOcc T right).1.length)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q))
    (P Q : List (Fin m × Bool)) (Npow : ℕ) (hNpow : 4 ≤ Npow)
    (hPower : (words T).toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (hLeftRoom : P.length + 2 * a.toWord.length < newPrefix.length)
    (hRightRoom : newPrefix.length < P.length + (Npow - 2) * a.toWord.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate Npow a.toWord).flatten) L u
          R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (query : Fin (i.val + 1)) (hDifferent : choice query.val ≠ otherChoice query.val) :
    ∃ first : Fin M, Fin.castLE hKM (Fin.last i.val) < first ∧ first < giant ∧
      ∀ x : Fin M, Fin.castLE hKM (Fin.last i.val) < x → x < giant → first ≤ x := by
  classical
  let last : Fin (i.val + 1) := Fin.last i.val
  let boundary := Fin.castLE hKM last
  let candidates := Finset.univ.filter (fun x : Fin M => boundary < x ∧ x < giant)
  have hIndex : Fin.castLE hKN last = i := Fin.ext rfl
  have hEmpty := hCube ∅ last
  simp only [Finset.image_empty] at hEmpty
  rw [hIndex] at hEmpty
  have hcPositive : 0 < c.toWord.length := List.length_pos_iff.mpr (fun heq =>
    (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) c hc).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp heq))
  have hSourceBefore : (signedOcc ∅ i).1.length < oldPrefix.length := by
    have hLength := congrArg List.length hSourceGuard
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLength
    omega
  have hBoundaryBefore : (otherFamilyOcc ∅ boundary).1.length < oldPrefix.length := by
    have hEq := hEmpty.1
    change (signedOcc ∅ i).1 = (otherSignedOcc ∅ boundary).1 at hEq
    rw [((hOtherRun.signed.side ∅ boundary).unprocessed (Finset.notMem_empty boundary)).1] at hEq
    simpa only [hEq] using hSourceBefore
  have hGiantStart : oldPrefix.length ≤ (otherFamilyOcc ∅ giant).1.length := by
    simpa only [((hOtherRun.signed.side ∅ giant).unprocessed (Finset.notMem_empty giant)).1]
      using hInputGiant
  have hBoundaryGiant : boundary < giant := by
    by_contra hNot
    have hOrder := hOtherRun.family.ordered.monotone (show giant ≤ boundary by omega)
    omega
  have hNonempty : candidates.Nonempty := by
    by_contra hNone
    have hNextM : i.val + 1 < M := by
      have hBound := giant.isLt
      change i.val < giant.val at hBoundaryGiant
      omega
    have hGiantValue : giant.val = i.val + 1 := by
      have hAfter : i.val < giant.val := hBoundaryGiant
      by_contra hNot
      let x : Fin M := ⟨i.val + 1, hNextM⟩
      have hx : x ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      · exact hNone ⟨x, hx⟩
      · constructor
        · change i.val < i.val + 1
          omega
        · change i.val + 1 < giant.val
          omega
    have hGiant : giant = (⟨i.val + 1, hNextM⟩ : Fin M) := Fin.ext hGiantValue
    have hNextStart : oldPrefix.length ≤ (otherSignedOcc ∅ ⟨i.val + 1, hNextM⟩).1.length := by
      simpa only [hGiant] using hInputGiant
    have hAgree := rank_all_prefix_choices_eq_before_input_giant_from_actual_nearest_pair
      (hRun := hRun) (hOtherRun := hOtherRun) hm hn hbound hr hprev i
      hKN hKM hNextM hCube S T hSubset hLater
      oldPrefix newPrefix sourceTail inputTail before after corridor hSourceWord hInputWord
      hLeftSourceWord hLeftInputWord hRetained hNewPrefix c hc hSourceGuard hNextStart
      d e f hd he hf between₁ between₂ hThree hFinalBound hProcessedLong
      right hRight hNoInterior hRightStart
      a ha hcan hnot P Q Npow hNpow hPower hLeftRoom hRightRoom hSmall query
    exact hDifferent hAgree
  let first := candidates.min' hNonempty
  have hFirst := (Finset.mem_filter.mp (Finset.min'_mem candidates hNonempty)).2
  refine ⟨first, hFirst.1, hFirst.2, ?_⟩
  intro x hxBoundary hxGiant
  exact Finset.min'_le candidates x (Finset.mem_filter.mpr
    ⟨Finset.mem_univ x, hxBoundary, hxGiant⟩)

include hRun hOtherRun in
theorem rank_original_whole_prefix_owner_stays_eligible_at_retained_prefix
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (i p : Fin N) (hip : i < p)
    (hKN : i.val + 1 ≤ N) (hKM : i.val + 1 ≤ M)
    (hCube : ∀ S : Finset (Fin (i.val + 1)), ∀ k : Fin (i.val + 1),
      (signedOcc (S.image (Fin.castLE hKN)) (Fin.castLE hKN k)).1 =
          (otherSignedOcc (S.image (Fin.castLE hKM)) (Fin.castLE hKM k)).1 ∧
      (signedOcc (S.image (Fin.castLE hKN)) (Fin.castLE hKN k)).2.1 =
          (otherSignedOcc (S.image (Fin.castLE hKM)) (Fin.castLE hKM k)).2.1 ∧
      signedRoots (S.image (Fin.castLE hKN)) (Fin.castLE hKN k) =
          otherSignedRoots (S.image (Fin.castLE hKM)) (Fin.castLE hKM k))
    (S : Finset (Fin (i.val + 1))) (T : Finset (Fin N))
    (hSubset : S.image (Fin.castLE hKN) ⊆ T)
    (hLater : ∀ k ∈ T, k ∉ S.image (Fin.castLE hKN) → p < k)
    (oldPrefix newPrefix sourceTail inputTail : List (Fin m × Bool))
    (hSourceWord : A.toWord = oldPrefix ++ sourceTail)
    (hInputWord : B.toWord = oldPrefix ++ inputTail)
    (hLeftSourceWord : (words (S.image (Fin.castLE hKN))).toWord = newPrefix ++ sourceTail)
    (hLeftInputWord : (otherWords (S.image (Fin.castLE hKM))).toWord = newPrefix ++ inputTail)
    (hRetained : newPrefix <+: (words T).toWord)
    (hWhole : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length < oldPrefix.length)
    (hDifferent : choice i.val ≠ otherChoice i.val) :
    78 * (signedRoots T p).toWord.length ≤ (signedOcc T p).2.1.length := by
  classical
  let base := S.image (Fin.castLE hKN)
  let otherBase := S.image (Fin.castLE hKM)
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hBaseBefore (k : Fin N) (hk : k ∈ base) : k ≤ i := by
    obtain ⟨a, _ha, rfl⟩ := Finset.mem_image.mp hk
    change a.val ≤ i.val
    have := a.isLt
    omega
  have hLeft (k : Fin N) (hk : k ∈ base) : k < p := lt_of_le_of_lt (hBaseBefore k hk) hip
  have hpNot : p ∉ T := by
    intro hp
    by_cases hpBase : p ∈ base
    · exact (not_lt_of_ge (hBaseBefore p hpBase)) hip
    · exact (lt_irrefl p) (hLater p hp hpBase)
  obtain ⟨q, bridge, hqValue, hPrefix, hRight, hMatch, _hRoot, hPeriod⟩ :=
    rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound hCore
      oldPrefix sourceTail inputTail hSourceWord hInputWord p hWhole
  have hBridgePositive : 0 < bridge.length := by
    have hLength := congrArg List.length hPrefix
    simp only [List.length_append] at hLength
    omega
  have hOtherLeft (k : Fin M) (hk : k ∈ otherBase) : k < q := by
    obtain ⟨a, _ha, rfl⟩ := Finset.mem_image.mp hk
    change a.val < q.val
    have := a.isLt
    change i.val < p.val at hip
    omega
  have hRightBase := (hRun.signed.right_context_and_cap_eq_empty_of_left_mask p base hLeft).1
  have hRightOther := (hOtherRun.signed.right_context_and_cap_eq_empty_of_left_mask q otherBase
      hOtherLeft).1
  have hEmpty := ((hRun.signed.side ∅ p).unprocessed (Finset.notMem_empty p)).1
  have hOtherEmpty := ((hOtherRun.signed.side ∅ q).unprocessed (Finset.notMem_empty q)).1
  have hRightBaseExact : (signedOcc base p).2.2 = bridge ++ sourceTail := by
    simpa only [hEmpty, hRight] using hRightBase
  have hRightOtherExact : (otherSignedOcc otherBase q).2.2 = bridge ++ inputTail := by
    simpa only [hOtherEmpty, hMatch] using hRightOther
  have hBaseWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side base p).maximal).2.1
  have hOtherWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hOtherRun.signed.side otherBase q).maximal).2.1
  have hBaseLength := congrArg List.length hBaseWord
  have hOtherLength := congrArg List.length hOtherWord
  rw [hLeftSourceWord, hRightBaseExact] at hBaseLength
  rw [hLeftInputWord, hRightOtherExact] at hOtherLength
  simp only [List.length_append] at hBaseLength hOtherLength
  have hInside : (signedOcc base p).1.length + (signedOcc base p).2.1.length < newPrefix.length
      := by
    omega
  obtain ⟨rest, _hRest, hCut, _hTail, hTransferred⟩ :=
    exists_maximalRankOccurrence_in_common_prefix m n hm hn hbound (r + 1) hCore
      (words base) (otherWords otherBase) newPrefix sourceTail inputTail
      (signedOcc base p).1 (signedOcc base p).2.1 (signedOcc base p).2.2
      hLeftSourceWord hLeftInputWord (hRun.signed.side base p).maximal hInside
  have hRestLength : rest.length = bridge.length := by
    have hLength := congrArg List.length hCut
    simp only [List.length_append] at hLength
    omega
  have hSameOther := maximalRankOccurrence_suffixLength_injOn n (r + 1) (otherWords otherBase)
    (x₁ := ((signedOcc base p).1, (signedOcc base p).2.1, rest ++ inputTail))
    (x₂ := otherSignedOcc otherBase q)
    hTransferred (hOtherRun.signed.side otherBase q).maximal (by
      change (rest ++ inputTail).length = (otherSignedOcc otherBase q).2.2.length
      rw [hRightOtherExact]
      simp only [List.length_append, hRestLength])
  have hBodyOther : (otherSignedOcc otherBase q).2.1 = (signedOcc base p).2.1 :=
    (congrArg (fun t => t.2.1) hSameOther).symm
  have hStart : (signedOcc T p).1 = (signedOcc base p).1 := by
    let value := fun U : Finset (Fin N) => (signedOcc U p).1
    have hFace (U : Finset (Fin N)) (_hU : U ⊆ T) (k : Fin N)
        (hk : k ∈ T \ U) (hRemove : ¬(¬p < k)) : value (insert k U) = value U := by
      have hpk : p < k := by simpa only [not_not] using hRemove
      exact ((hRun.signed.face U k (Finset.mem_sdiff.mp hk).2 p (ne_of_lt hpk)).before_context
          hpk).1
    have hFilter : T.filter (fun k => ¬p < k) = base := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hk, hKeep⟩
        by_cases hkBase : k ∈ base
        · exact hkBase
        · exact False.elim (hKeep (hLater k hk hkBase))
      · intro hk
        exact ⟨hSubset hk, fun h => (not_lt_of_ge (hLeft k hk).le) h⟩
    have h := finite_subset_locality (fun k : Fin N => ¬p < k) T value hFace
      T (Finset.Subset.refl _)
    simpa only [hFilter, value] using h
  obtain ⟨finalTail, hFinalTail⟩ := hRetained
  obtain ⟨restFinal, _hRestFinal, _hCutFinal, _hTailFinal, hTransferredFinal⟩ :=
    exists_maximalRankOccurrence_in_common_prefix m n hm hn hbound (r + 1) hCore
      (words base) (words T) newPrefix sourceTail finalTail
      (signedOcc base p).1 (signedOcc base p).2.1 (signedOcc base p).2.2
      hLeftSourceWord hFinalTail.symm (hRun.signed.side base p).maximal hInside
  have hSameFinal := hTransferredFinal.eq_of_same_start (words T)
    (signedOcc base p).1 (signedOcc base p).2.1 (restFinal ++ finalTail)
    (signedOcc T p).1 (signedOcc T p).2.1 (signedOcc T p).2.2
    (hRun.signed.side T p).maximal (congrArg List.length hStart.symm)
  have hBodyFinal : (signedOcc T p).2.1 = (signedOcc base p).2.1 := hSameFinal.2.1.symm
  rw [(hRun.signed.side T p).period_length]
  by_contra hNot
  have hSmall : (signedOcc T p).2.1.length < 78 * lengths p := by omega
  have hAdjacent : p.val = i.val + 1 := by
    by_contra hNotAdjacent
    let value := fun U : Finset (Fin N) => (signedOcc U p).2.1
    have hFace (U : Finset (Fin N)) (_hU : U ⊆ base) (k : Fin N)
        (hk : k ∈ base \ U) (_hRemove : ¬False) : value (insert k U) = value U := by
      have hki := hBaseBefore k (Finset.mem_sdiff.mp hk).1
      have hkp := hLeft k (Finset.mem_sdiff.mp hk).1
      have hNotEdge : ¬(k ⋖ p ∨ p ⋖ k) := by
        intro h
        rcases h with h | h
        · have hv := h
          rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq] at hv
          change k.val ≤ i.val at hki
          change i.val < p.val at hip
          omega
        · exact (not_lt_of_ge hkp.le) h.lt
      exact ((hRun.signed.face U k (Finset.mem_sdiff.mp hk).2 p (ne_of_lt hkp).symm).noninteracting
        (fun h => hNotEdge ((hRun.family.graph k p).mp h))).1
    have h := finite_subset_locality (fun _ : Fin N => False) base value hFace
      base (Finset.Subset.refl _)
    simp only [Finset.filter_false, value] at h
    have hLong := (hRun.family.original_bounds p).1
    rw [hBodyFinal, h, hEmpty] at hSmall
    omega
  have hNext : i.val + 1 < N := by omega
  have hOtherNext : i.val + 1 < M := by
    have := q.isLt
    omega
  have hpIndex : p = (⟨i.val + 1, hNext⟩ : Fin N) := Fin.ext hAdjacent
  have hqIndex : q = (⟨i.val + 1, hOtherNext⟩ : Fin M) := Fin.ext (by omega)
  have hMarginal : ∃ l v, cost ⟨i.val + 1, hNext⟩ l false v < 78 := by
    obtain ⟨l, v, hRow⟩ := hRun.tables.exists_row_at_corner T p
    simp only [ite_eq_right hpNot] at hRow
    refine ⟨l, v, ?_⟩
    rw [← hpIndex, ← hRow]
    apply (div_lt_iff₀ (show (0 : ℚ) < lengths p from Nat.cast_pos.mpr (hRun.tables.period_pos
        p))).mpr
    exact_mod_cast hSmall
  have hOtherMarginal : ∃ l v, otherCost ⟨i.val + 1, hOtherNext⟩ l false v < 78 := by
    have hqNot : q ∉ otherBase := fun h => (lt_irrefl q) (hOtherLeft q h)
    obtain ⟨l, v, hRow⟩ := hOtherRun.tables.exists_row_at_corner otherBase q
    simp only [ite_eq_right hqNot] at hRow
    refine ⟨l, v, ?_⟩
    rw [← hqIndex, ← hRow]
    apply (div_lt_iff₀ (show (0 : ℚ) < otherLengths q from
      Nat.cast_pos.mpr (hOtherRun.tables.period_pos q))).mpr
    have hSmallOther : (otherSignedOcc otherBase q).2.1.length < 78 * otherLengths q := by
      rw [hBodyOther, hPeriod, ← hBodyFinal]
      exact hSmall
    exact_mod_cast hSmallOther
  have hAgree := rank_last_prefix_winner_choice_eq_before_two_marginal_neighbors
    m n hm hn hbound (r + 1) (by omega) triangles (fun q hq => hprev q (by omega))
    A B N M lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc
        sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
        allowedLeft allowedRight
    minimum corners otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc
        otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hRun hOtherRun
    hKN hKM hCube hNext hMarginal hOtherNext hOtherMarginal (Fin.last i.val) rfl
  exact hDifferent hAgree

include hRun in
private theorem owner_body_eq_in_coherent_retained_middle
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles)
    (base T : Finset (Fin N)) (p : Fin N) (hSubset : base ⊆ T)
    (hLeft : ∀ k ∈ base, k < p) (hRight : ∀ k ∈ T, k ∉ base → p < k)
    (sourceHead outputHead Z sourceTail outputTail : List (Fin m × Bool))
    (hSource : A.toWord = sourceHead ++ Z ++ sourceTail)
    (hBase : (words base).toWord = outputHead ++ Z ++ sourceTail)
    (hFinal : (words T).toWord = outputHead ++ Z ++ outputTail)
    (hStart : sourceHead.length < (familyOcc ∅ p).1.length)
    (hEnd : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length <
      sourceHead.length + Z.length) :
    (signedOcc T p).2.1 = (familyOcc ∅ p).2.1 := by
  classical
  have hEmpty := ((hRun.signed.side ∅ p).unprocessed (Finset.notMem_empty p)).1
  have hMax : IsMaximalRankOccurrence n (r + 1) A
      (familyOcc ∅ p).1 (familyOcc ∅ p).2.1 (familyOcc ∅ p).2.2 := by
    simpa only [hEmpty, hRun.family.source] using (hRun.signed.side ∅ p).maximal
  obtain ⟨before, after, hZ, _hBefore, hAfter, hLeftCut, hRightCut, hTransferred⟩ :=
    hMax.in_common_middle m n hm hn hbound (r + 1) hCore A (words base)
      (familyOcc ∅ p).1 (familyOcc ∅ p).2.1 (familyOcc ∅ p).2.2
      sourceHead sourceTail outputHead sourceTail Z hSource hBase hStart hEnd
  have hR := (hRun.signed.right_context_and_cap_eq_empty_of_left_mask p base hLeft).1
  have hRExact : (signedOcc base p).2.2 = after ++ sourceTail := by
    simpa only [hEmpty, hRightCut] using hR
  have hSame := maximalRankOccurrence_suffixLength_injOn n (r + 1) (words base)
    (x₁ := (outputHead ++ before, (familyOcc ∅ p).2.1, after ++ sourceTail))
    (x₂ := signedOcc base p)
    hTransferred (hRun.signed.side base p).maximal (by
      change (after ++ sourceTail).length = (signedOcc base p).2.2.length
      rw [hRExact])
  have hBaseLeft : (signedOcc base p).1 = outputHead ++ before :=
    (congrArg (fun t => t.1) hSame).symm
  have hBaseBody : (signedOcc base p).2.1 = (familyOcc ∅ p).2.1 :=
    (congrArg (fun t => t.2.1) hSame).symm
  have hInside : (signedOcc base p).1.length + (signedOcc base p).2.1.length <
      (outputHead ++ Z).length := by
    have hLength := congrArg List.length hZ
    have hPositive := List.length_pos_iff.mpr hAfter
    simp only [hBaseLeft, hBaseBody, List.length_append] at hLength ⊢
    omega
  have hLeftEq : (signedOcc T p).1 = (signedOcc base p).1 := by
    let value := fun U : Finset (Fin N) => (signedOcc U p).1
    have hFace (U : Finset (Fin N)) (_hU : U ⊆ T) (k : Fin N)
        (hk : k ∈ T \ U) (hRemove : ¬(¬p < k)) : value (insert k U) = value U := by
      have hpk : p < k := by simpa only [not_not] using hRemove
      exact ((hRun.signed.face U k (Finset.mem_sdiff.mp hk).2 p (ne_of_lt hpk)).before_context
          hpk).1
    have hFilter : T.filter (fun k => ¬p < k) = base := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hk, hKeep⟩
        by_cases hkBase : k ∈ base
        · exact hkBase
        · exact False.elim (hKeep (hRight k hk hkBase))
      · intro hk
        exact ⟨hSubset hk, fun h => (not_lt_of_ge (hLeft k hk).le) h⟩
    have h := finite_subset_locality (fun k : Fin N => ¬p < k) T value hFace
      T (Finset.Subset.refl _)
    simpa only [hFilter, value] using h
  obtain ⟨rest, _hRest, _hCut, _hTail, hFinalMax⟩ :=
    exists_maximalRankOccurrence_in_common_prefix m n hm hn hbound (r + 1) hCore
      (words base) (words T) (outputHead ++ Z) sourceTail outputTail
      (signedOcc base p).1 (signedOcc base p).2.1 (signedOcc base p).2.2
      (by simpa only [List.append_assoc] using hBase)
      (by simpa only [List.append_assoc] using hFinal)
      (hRun.signed.side base p).maximal hInside
  have hActual := hFinalMax.eq_of_same_start (words T)
    (signedOcc base p).1 (signedOcc base p).2.1 (rest ++ outputTail)
    (signedOcc T p).1 (signedOcc T p).2.1 (signedOcc T p).2.2
    (hRun.signed.side T p).maximal (congrArg List.length hLeftEq.symm)
  exact hActual.2.1.symm.trans hBaseBody

include hRun in
theorem rank_original_owner_stays_eligible_after_coherently_retained_marker_span
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankCoreHypotheses m n q triangles)
    (base T : Finset (Fin N)) (p : Fin N) (hSubset : base ⊆ T)
    (hLeft : ∀ k ∈ base, k < p) (hRight : ∀ k ∈ T, k ∉ base → p < k)
    (sourceHead outputHead Z sourceTail outputTail before after block H : List (Fin m × Bool))
    (hSource : A.toWord = sourceHead ++ Z ++ sourceTail)
    (hBase : (words base).toWord = outputHead ++ Z ++ sourceTail)
    (hFinal : (words T).toWord = outputHead ++ Z ++ outputTail)
    (foreign c : FreeGroup (Fin m)) (hPrimitive : IsPrimitive foreign)
    (hCanonical : IsCyclicallyCanonical n r foreign)
    (hAbsent : foreign ^ n ∉ (⋃ q ≤ r + 1, relators n q))
    (hc : c ^ n ∈ relators n (r + 1))
    (hRotated : List.IsRotated block foreign.toWord)
    (hBlock : block = (List.replicate 15 c.toWord).flatten ++ H)
    (hZ : Z = before ++ block ++ (List.replicate 15 c.toWord).flatten ++ after)
    (hSpanEnd : (sourceHead ++ before ++ block ++ (List.replicate 15 c.toWord).flatten).length ≤
      (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length)
    (hEnd : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length <
      sourceHead.length + Z.length) :
    78 * (signedRoots T p).toWord.length ≤ (signedOcc T p).2.1.length := by
  classical
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => hprev q (by omega)
  have hEmpty := ((hRun.signed.side ∅ p).unprocessed (Finset.notMem_empty p)).1
  have hMarkWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side ∅ p).maximal).2.1
  rw [hEmpty, hRun.family.source] at hMarkWord
  have hSpanWord : A.toWord = (sourceHead ++ before) ++
      (block ++ (List.replicate 15 c.toWord).flatten) ++ (after ++ sourceTail) := by
    simpa only [hZ, List.append_assoc] using hSource
  have hStart : (sourceHead ++ before).length < (familyOcc ∅ p).1.length := by
    by_contra hNot
    have hSpan : block ++ (List.replicate 15 c.toWord).flatten <:+: (familyOcc ∅ p).2.1 := by
      apply isInfix_of_literal_interval_containment A.toWord (sourceHead ++ before)
        (block ++ (List.replicate 15 c.toWord).flatten) (after ++ sourceTail)
        (familyOcc ∅ p).1 (familyOcc ∅ p).2.1 (familyOcc ∅ p).2.2
        hSpanWord hMarkWord (by omega)
      simpa only [List.length_append, Nat.add_assoc] using hSpanEnd
    obtain ⟨J, hFraction⟩ := (hRun.signed.side ∅ p).fractional
    rw [hEmpty] at hFraction
    exact not_periodic_marker_span_in_relator_fraction m n hm hn hbound (r + 1) (by omega) hCore
      foreign (signedRoots ∅ p) c hPrimitive hCanonical hAbsent
      (hRun.signed.side ∅ p).relator hc block H hRotated hBlock J
        (hSpan.trans hFraction.isInfix)
  have hBody := owner_body_eq_in_coherent_retained_middle (hRun := hRun)
    hm hn hbound hCore base T p hSubset hLeft hRight
    sourceHead outputHead Z sourceTail outputTail hSource hBase hFinal
    (by simp only [List.length_append] at hStart; omega) hEnd
  rw [(hRun.signed.side T p).period_length, hBody]
  exact (hRun.family.original_bounds p).1

end ActualLast

section ActualPrefixStop

variable {m n r Ns : ℕ} {C : FreeGroup (Fin m)}
    {lengths : Fin Ns → ℕ}
    {cores : Fin Ns → List (Fin m × Bool)} {coreRoots : Fin Ns → FreeGroup (Fin m)}
    {words : Finset (Fin Ns) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideCores : Fin Ns → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)}
    {cost : Fin Ns → Bool → Bool → Bool → ℚ}
    {interacts : Fin Ns → Fin Ns → Prop}
    {allowedLeft allowedRight : Fin Ns → Bool → Prop}
    {minimum : Fin Ns → Bool → Bool × Bool}
    {corners : Fin Ns → Bool → Finset (Fin Ns)} {choice : ℕ → Bool}
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners choice)

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (Hinput : FreeGroup (Fin m)) (hCanonical : Hinput ∈ canonicalWords n (r + 1))
    (oldPrefix newPrefix sourceTail inputTail lostPrefix cap leftTail : List (Fin m × Bool))
    (hSource : C.toWord = oldPrefix ++ sourceTail)
    (hInput : Hinput.toWord = oldPrefix ++ inputTail)
    (T : Finset (Fin Ns)) (i j : Fin Ns)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k)
    (hSourceRight : oldPrefix.length < (familyOcc ∅ j).1.length)
    (hLastWhole : ∀ k : Fin Ns,
      (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ oldPrefix.length → k ≤ i)
    (hOriginalCut : oldPrefix = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostPrefix ++ leftTail)
    (hActualCut : newPrefix = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ cap ++ leftTail)
    (hLeftOnly : (words (T.filter (fun k => k ≤ i))).toWord = newPrefix ++ sourceTail)
    (hRetained : newPrefix <+: (words T).toWord)
    (hActualBound : ∀ k, ((signedOcc T k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hChanged : choice i.val = true)
    (testedEnd : ℕ)
    (hHeldEnd : testedEnd ≤ (signedOcc T j).1.length + (signedOcc T j).2.1.length)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q)) (hc : c ^ n ∈ relators n (r + 1))
    (hAvoid : ¬(List.replicate 15 c.toWord).flatten <:+: cap)
    (block H phasePrefix phaseTail : List (Fin m × Bool))
    (hRotate : List.IsRotated block a.toWord)
    (hBlock : block = (List.replicate 15 c.toWord).flatten ++ H)
    (M : ℕ)
    (hPower : (words T).toWord = phasePrefix ++ (List.replicate M block).flatten ++ phaseTail)
    (hWindowEnd : phasePrefix.length + M * block.length ≤ testedEnd)

namespace rank_capped_post_owner_corridor_marker_count_le_four_of_changed_prefix

include hRun hm hn hbound hr hprev Hinput oldPrefix newPrefix inputTail lostPrefix hInput T i
    hActualBound hChanged a c ha hcan hnot hc block H phasePrefix phaseTail hRotate
    hBlock M in
private theorem corridor_count_of_input_alignment :
    let marker : List (Fin m × Bool) := (List.replicate 15 c.toWord).flatten
    let steps : ℕ := 4
    ∀ (q : ℕ),
    ∀ (_ : ℕ),
    let phaseBefore : List (Fin m × Bool) := phasePrefix ++ (List.replicate q block).flatten
    let span : List (Fin m × Bool) := (List.replicate steps block).flatten ++ marker
    let phaseAfter : List (Fin m × Bool) := H ++ (List.replicate (M - q - steps - 1)
      block).flatten ++ phaseTail
    ∀ (_ : (words T).toWord = phaseBefore ++ span ++ phaseAfter),
    ∀ (_ : phaseBefore.length + span.length ≤ newPrefix.length),
    let ownHead : List (Fin m × Bool) := (signedOcc T i).1 ++ (signedOcc T i).2.1
    ∀ (before : List (Fin m × Bool)),
    ∀ (after : List (Fin m × Bool)),
    ∀ (_ : ∀ q ≤ r + 1 - 1, RankCoreHypotheses m n q triangles),
    ∀ (rest : List (Fin m × Bool)),
    let oldOwn : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
    let lead : List (Fin m × Bool) := lostPrefix ++ rest ++ H
    let corridor : List (Fin m × Bool) := before ++ marker ++ H ++ marker ++ H ++ marker
    let tail : List (Fin m × Bool) := H ++ block ++ marker ++ after
    let oldCut : List (Fin m × Bool) := oldOwn ++ lead ++ marker ++ H ++ marker
    let newCut : List (Fin m × Bool) := ownHead ++ corridor
    ∀ (_ : oldPrefix = oldCut ++ tail),
    let base : Finset (Fin Ns) := {k ∈ T | k ≤ i}
    ∀ (Minput : ℕ),
    ∀ (ls : Fin Minput → ℕ),
    ∀ (cs : Fin Minput → List (Fin m × Bool)),
    ∀ (crs : Fin Minput → FreeGroup (Fin m)),
    ∀ (ws : Finset (Fin Minput) → FreeGroup (Fin m)),
    ∀ (fs : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (frs : Finset (Fin Minput) → Fin Minput → FreeGroup (Fin m)),
    ∀ (fls : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool)),
    ∀ (frrs : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool)),
    ∀ (ss : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (srs : Finset (Fin Minput) → Fin Minput → FreeGroup (Fin m)),
    ∀ (os : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (ors : Finset (Fin Minput) → Fin Minput → FreeGroup (Fin m)),
    ∀ (ols : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool)),
    ∀ (orrs : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool)),
    ∀ (scs : Fin Minput → Bool → List (Fin m × Bool)),
    ∀ (scrs : Fin Minput → Bool → FreeGroup (Fin m)),
    ∀ (costs : Fin Minput → Bool → Bool → Bool → ℚ),
    ∀ (edges : Fin Minput → Fin Minput → Prop),
    ∀ (als : Fin Minput → Bool → Prop),
    ∀ (ars : Fin Minput → Bool → Prop),
    ∀ (mins : Fin Minput → Bool → Bool × Bool),
    ∀ (cns : Fin Minput → Bool → Finset (Fin Minput)),
    ∀ (bits : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) Minput Hinput ls cs crs ws fs frs fls frrs ss
      srs os ors ols orrs scs scrs costs
      edges als ars mins cns bits),
    ∀ (_ : ∀ (j : Fin Minput), bits (↑j : ℕ) = false),
    ∀ (_ : ∀ (k : Fin Minput), (↑k : ℕ) = (↑i : ℕ) + 1 → oldPrefix.length ≤ (os ∅ k).1.length
      + (os ∅ k).2.1.length),
    ∀ (_ : Hinput.toWord = oldCut ++ (tail ++ inputTail)),
    ∀ (hKN : (↑i : ℕ) + 1 ≤ Ns),
    ∀ (hKM : (↑i : ℕ) + 1 ≤ Minput),
    ∀ (_ : ∀ (U : Finset (Fin ((↑i : ℕ) + 1))) (k : Fin ((↑i : ℕ) + 1)),
      (signedOcc (Finset.image (Fin.castLE hKN) U) (Fin.castLE hKN k)).1 =
          (os (Finset.image (Fin.castLE hKM) U) (Fin.castLE hKM k)).1 ∧
        (signedOcc (Finset.image (Fin.castLE hKN) U) (Fin.castLE hKN k)).2.1 =
            (os (Finset.image (Fin.castLE hKM) U) (Fin.castLE hKM k)).2.1 ∧
          signedRoots (Finset.image (Fin.castLE hKN) U) (Fin.castLE hKN k) =
            ors (Finset.image (Fin.castLE hKM) U) (Fin.castLE hKM k)),
    let last : Fin ((↑i : ℕ) + 1) := Fin.last (↑i : ℕ)
    ∀ (_ : Fin.castLE hKN last = i),
    let otherI : Fin Minput := Fin.castLE hKM last
    let S : Finset (Fin ((↑i : ℕ) + 1)) := {k | Fin.castLE hKN k ∈ base}
    let otherBase : Finset (Fin Minput) := Finset.image (Fin.castLE hKM) S
    ∀ (_ : (ws otherBase).toWord = newCut ++ (tail ++ inputTail)),
    ∀ (_ : ∀ k ∈ otherBase, k ≤ otherI),
    ∀ (finalTail : List (Fin m × Bool)),
    ∀ (_ : newCut ++ finalTail = (words T).toWord),
    ∀ (_ : newCut = (os otherBase otherI).1 ++ (os otherBase otherI).2.1 ++ corridor),
    ∀ (_ : oldCut = (os ∅ otherI).1 ++ (os ∅ otherI).2.1 ++ lead ++ marker ++ (H ++ marker)),
    ∀ (_ : (os {otherI} otherI).2.1.length ≤ (n - 46) * (ors {otherI} otherI).toWord.length),
    ∀ (_ : marker ++ H ++ marker ++ H ++ marker <:+: corridor),
    ∀ (_ : ∀ (k : Fin Ns), i ⋖ k → newCut.length < (signedOcc T k).1.length),
    False := by
  classical
  intro marker steps q l phaseBefore span phaseAfter hSpanWord hSpanEnd ownHead before after
    hCore rest oldOwn lead corridor tail oldCut newCut hOldPrefix base Minput ls cs crs ws fs
    frs fls frrs ss srs os ors ols orrs scs scrs costs edges als ars mins cns bits hComparison
    hFalse hInputNextEnd hInputWord hKN hKM hCube last hIndex otherI S otherBase hLeftOther
    hOtherBaseBefore finalTail hFinalTail hOtherCut hOriginalGuard hUpperOther hGuards hCStart
  have hOtherStart (k : Fin Minput) (hk : k.val = i.val + 1) : oldCut.length <
      (os ∅ k).1.length := by
    by_contra hNot
    have hWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp (hComparison.signed.side ∅
        k).maximal).2.1
    rw [hComparison.family.source] at hWord
    have hSpanWord : Hinput.toWord = (oldCut ++ H) ++ (block ++ marker) ++ (after ++
        inputTail) := by
      simpa only [hOldPrefix, tail, List.append_assoc] using hInput
    have hSpanEnd : (oldCut ++ H).length + (block ++ marker).length ≤
        (os ∅ k).1.length + (os ∅ k).2.1.length := by
      have h := hInputNextEnd k hk
      have hLen := congrArg List.length hOldPrefix
      simp only [tail, List.length_append] at hLen ⊢
      omega
    have hSpan : block ++ marker <:+: (os ∅ k).2.1 :=
      isInfix_of_literal_interval_containment Hinput.toWord (oldCut ++ H)
        (block ++ marker) (after ++ inputTail) (os ∅ k).1 (os ∅ k).2.1 (os ∅ k).2.2
        hSpanWord hWord (by simp only [List.length_append]; omega) hSpanEnd
    obtain ⟨J, hFraction⟩ := (hComparison.signed.side ∅ k).fractional
    exact not_periodic_marker_span_in_relator_fraction m n hm hn hbound (r + 1) (by omega) hCore
      a (ors ∅ k) c ha hcan hnot (hComparison.signed.side ∅ k).relator hc block H hRotate hBlock J
        (hSpan.trans hFraction.isInfix)
  have hClosed : ∀ k v : Fin Ns, k ⋖ v → k.val < i.val + 1 → i.val + 1 ≤ v.val → ¬interacts k
      v := by
    intro k v hkv hk hv
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hkv)
    have hkEq : k = i := Fin.ext (by change k.val + 1 = v.val at hStep; omega)
    have hiv : i ⋖ v := hkEq ▸ hkv
    have hVWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp (hRun.signed.side T
        v).maximal).2.1
    obtain ⟨later, hLaterWord⟩ := List.prefix_of_prefix_length_le
      (show newCut <+: (words T).toWord from ⟨finalTail, hFinalTail⟩)
      (show (signedOcc T v).1 <+: (words T).toWord from
        ⟨(signedOcc T v).2.1 ++ (signedOcc T v).2.2, by simpa only [List.append_assoc] using
            hVWord.symm⟩)
      (hCStart v hiv).le
    let gap := corridor ++ later
    have hGap : (signedOcc T v).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ gap := by
      simpa only [gap, newCut, ownHead, List.append_assoc] using hLaterWord.symm
    have hNo := rank_no_essential_interaction_of_three_guards_at_bounded_base
      hRun.family hRun.signed hm hn hbound (by omega) hCore rankCertificationSequence
      interacts allowedLeft allowedRight hRun.policy T hActualBound i v hiv gap hGap c c c hc hc
          hc H H
      (hGuards.trans ⟨[], later, by simp only [gap, List.nil_append]⟩)
    simpa only [hkEq] using hNo
  have hClosedOther : ∀ k v : Fin Minput, k ⋖ v → k.val < i.val + 1 → i.val + 1 ≤ v.val → ¬edges k
      v := by
    intro k v hkv hk hv
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hkv)
    have hkEq : k = otherI := Fin.ext (by
      change k.val + 1 = v.val at hStep
      change k.val = i.val
      omega)
    have hIv : otherI ⋖ v := hkEq ▸ hkv
    have hvValue : v.val = i.val + 1 := by change k.val + 1 = v.val at hStep; omega
    have hNo := no_interaction_after_retained_common_prefix
      (hFamily := hComparison.family) (hSigned := hComparison.signed)
      (hm := hm) (hn := hn) (hbound := hbound) (hs := by omega) (hprev := hCore)
      (sequence := rankCertificationSequence) (interacts := edges)
      (allowedLeft := als) (allowedRight := ars) (hPolicy := hComparison.policy)
      otherBase otherI v hIv hOtherBaseBefore oldCut newCut (tail ++ inputTail) lead (H ++ marker)
          corridor
      hInputWord hLeftOther c hc hOriginalGuard (hOtherStart v hvValue).le hOtherCut
      c c c hc hc hc H H hGuards hUpperOther
    simpa only [hkEq] using hNo
  have hAgreement := rank_winner_choices_eq_of_matching_closed_prefix m n hm hn hbound (r + 1)
    (by omega) triangles hprev C Hinput Ns Minput lengths cores coreRoots words familyOcc
        familyRoots
    familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
    sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    ls cs crs ws fs frs fls frrs ss srs os ors ols orrs scs scrs costs edges als ars mins cns
        choice bits
    hRun hComparison hKN hKM hCube hClosed hClosedOther
  have hBad : true = false := hChanged.symm.trans ((hAgreement last).trans (hFalse otherI))
  cases hBad

private abbrev SourceDecisionCorridorConstraints : Prop :=
    let marker : List (Fin m × Bool) := (List.replicate 15 c.toWord).flatten
    let steps : ℕ := 4
    ∀ (q : ℕ),
    ∀ (_ : ℕ),
    let phaseBefore : List (Fin m × Bool) := phasePrefix ++ (List.replicate q block).flatten
    let span : List (Fin m × Bool) := (List.replicate steps block).flatten ++ marker
    let phaseAfter : List (Fin m × Bool) := H ++ (List.replicate (M - q - steps - 1)
      block).flatten ++ phaseTail
    ∀ (_ : (words T).toWord = phaseBefore ++ span ++ phaseAfter),
    ∀ (_ : phaseBefore.length + span.length ≤ newPrefix.length),
    let ownHead : List (Fin m × Bool) := (signedOcc T i).1 ++ (signedOcc T i).2.1
    ∀ (actualTail : List (Fin m × Bool)),
    ∀ (_ : newPrefix ++ actualTail = (words T).toWord),
    ∀ (before : List (Fin m × Bool)),
    ∀ (after : List (Fin m × Bool)),
    ∀ (_ : ∀ q ≤ r + 1 - 1, RankCoreHypotheses m n q triangles),
    ∀ (_ : 0 < marker.length),
    ∀ (rest : List (Fin m × Bool)),
    let oldOwn : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
    let lead : List (Fin m × Bool) := lostPrefix ++ rest ++ H
    let corridor : List (Fin m × Bool) := before ++ marker ++ H ++ marker ++ H ++ marker
    let tail : List (Fin m × Bool) := H ++ block ++ marker ++ after
    let oldCut : List (Fin m × Bool) := oldOwn ++ lead ++ marker ++ H ++ marker
    let newCut : List (Fin m × Bool) := ownHead ++ corridor
    ∀ (_ : oldPrefix = oldCut ++ tail),
    ∀ (_ : newPrefix = newCut ++ tail),
    ∀ (_ : newCut <+: (words T).toWord),
    let base : Finset (Fin Ns) := {k ∈ T | k ≤ i}
    ∀ (_ : ∀ k ∈ base, k ≤ i),
    ∀ (_ : ∀ (k : Fin Ns),
      i ⋖ k →
        newCut.length + H.length + block.length + marker.length ≤ (signedOcc T k).1.length +
      (signedOcc T k).2.1.length),
    ∀ (Minput : ℕ),
    ∀ (ls : Fin Minput → ℕ),
    ∀ (cs : Fin Minput → List (Fin m × Bool)),
    ∀ (crs : Fin Minput → FreeGroup (Fin m)),
    ∀ (ws : Finset (Fin Minput) → FreeGroup (Fin m)),
    ∀ (fs : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (frs : Finset (Fin Minput) → Fin Minput → FreeGroup (Fin m)),
    ∀ (fls : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool)),
    ∀ (frrs : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool)),
    ∀ (ss : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (srs : Finset (Fin Minput) → Fin Minput → FreeGroup (Fin m)),
    ∀ (os : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (ors : Finset (Fin Minput) → Fin Minput → FreeGroup (Fin m)),
    ∀ (ols : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool)),
    ∀ (orrs : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool)),
    ∀ (scs : Fin Minput → Bool → List (Fin m × Bool)),
    ∀ (scrs : Fin Minput → Bool → FreeGroup (Fin m)),
    ∀ (costs : Fin Minput → Bool → Bool → Bool → ℚ),
    ∀ (edges : Fin Minput → Fin Minput → Prop),
    ∀ (als : Fin Minput → Bool → Prop),
    ∀ (ars : Fin Minput → Bool → Prop),
    ∀ (mins : Fin Minput → Bool → Bool × Bool),
    ∀ (cns : Fin Minput → Bool → Finset (Fin Minput)),
    ∀ (bits : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) Minput Hinput ls cs crs ws fs frs fls frrs ss
      srs os ors ols orrs scs scrs costs
      edges als ars mins cns bits),
    ∀ (_ : ∀ q ≤ r + 1 - 1, RankConstructionHypotheses m n q triangles),
    False

include hRun hm hn hbound hr hprev Hinput hCanonical oldPrefix newPrefix sourceTail inputTail
    lostPrefix hSource hInput T i hLastWhole hLeftOnly hActualBound hChanged a c ha
    hcan hnot hc block H phasePrefix phaseTail hRotate hBlock M in
private theorem corridor_count_of_source_decisions :
    SourceDecisionCorridorConstraints (n := n) (r := r) (words := words)
      (familyOcc := familyOcc) (signedOcc := signedOcc) (triangles := triangles)
      Hinput oldPrefix newPrefix lostPrefix T i c block H
      phasePrefix phaseTail M := by
  unfold SourceDecisionCorridorConstraints
  classical
  intro marker steps q l phaseBefore span phaseAfter hSpanWord hSpanEnd ownHead actualTail
    hActualTail before after hCore hMarkerPos rest oldOwn lead corridor tail oldCut newCut
    hOldPrefix hNewPrefix hNewCutRetained base hBaseBefore hCNextEnd Minput ls cs crs ws fs
    frs fls frrs ss srs os ors ols orrs scs scrs costs edges als ars mins cns bits hComparison
    hPrevious
  have hFalse := rank_winner_run_choices_false_of_canonical_source m n hm hn hbound
    (r + 1) (by omega) triangles hPrevious Hinput hCanonical Minput ls cs crs ws fs frs fls frrs
        ss srs
    os ors ols orrs scs scrs costs edges als ars mins cns bits hComparison
  have hInputNextEnd (k : Fin Minput) (hk : k.val = i.val + 1) :
      oldPrefix.length ≤ (os ∅ k).1.length + (os ∅ k).2.1.length := by
    by_contra hNot
    have hEmpty := ((hComparison.signed.side ∅ k).unprocessed (Finset.notMem_empty k)).1
    have hInside : (fs ∅ k).1.length + (fs ∅ k).2.1.length < oldPrefix.length := by
      simpa only [hEmpty] using lt_of_not_ge hNot
    obtain ⟨v, _rest, hValue, _hCommon, _hRight, hMatch, _hRoot, _hPeriod⟩ :=
      rank_original_label_value_in_common_prefix hComparison.family hRun.family hm hn hbound hCore
        oldPrefix inputTail sourceTail hInput hSource k hInside
    have hWholeV : (familyOcc ∅ v).1.length + (familyOcc ∅ v).2.1.length ≤ oldPrefix.length := by
      simpa only [hMatch] using hInside.le
    have hBeforeV := hLastWhole v hWholeV
    change v.val ≤ i.val at hBeforeV
    omega
  have hSourceWord : C.toWord = oldCut ++ (tail ++ sourceTail) := by
    simpa only [hOldPrefix, List.append_assoc] using hSource
  have hInputWord : Hinput.toWord = oldCut ++ (tail ++ inputTail) := by
    simpa only [hOldPrefix, List.append_assoc] using hInput
  have hLeftWord : (words base).toWord = newCut ++ (tail ++ sourceTail) := by
    simpa only [base, hNewPrefix, List.append_assoc] using hLeftOnly
  have hSourceI := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side ∅ i).maximal).2.1
  have hEmptyI := ((hRun.signed.side ∅ i).unprocessed (Finset.notMem_empty i)).1
  rw [hRun.family.source, hEmptyI] at hSourceI
  have hSourceTail : (familyOcc ∅ i).2.2 =
      lead ++ marker ++ H ++ marker ++ (tail ++ sourceTail) := by
    apply List.append_cancel_left (as := oldOwn)
    simpa only [oldOwn, oldCut, List.append_assoc] using hSourceI.symm.trans hSourceWord
  let cubeP := oldOwn ++ lead ++ marker ++ H
  have hCubeSource : C.toWord = cubeP ++ marker ++ (tail ++ sourceTail) := by
    simpa only [cubeP, oldCut, List.append_assoc] using hSourceWord
  have hCubeOther : Hinput.toWord = cubeP ++ marker ++ (tail ++ inputTail) := by
    simpa only [cubeP, oldCut, List.append_assoc] using hInputWord
  obtain ⟨hKN, hKM, hFullCube⟩ :=
      rank_signed_initial_prefix_cubes_of_two_guards_after_original_label
    hRun.family hComparison.family hRun.signed hComparison.signed hm hn hbound (by omega) hCore
      i c c hc hc cubeP (tail ++ sourceTail) (tail ++ inputTail) lead H
      hCubeSource hCubeOther hSourceTail
  have hCube (U : Finset (Fin (i.val + 1))) (k : Fin (i.val + 1)) :=
    (hFullCube U).choose_spec.2.2.2 k
  let last : Fin (i.val + 1) := Fin.last i.val
  have hIndex : Fin.castLE hKN last = i := Fin.ext rfl
  let otherI := Fin.castLE hKM last
  let S := Finset.univ.filter (fun k : Fin (i.val + 1) => Fin.castLE hKN k ∈ base)
  have hImage : S.image (Fin.castLE hKN) = base := by
    ext k
    constructor
    · intro hk
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_filter.mp hv).2
    · intro hk
      let v : Fin (i.val + 1) := ⟨k.val, by
        have := hBaseBefore k hk
        change k.val ≤ i.val at this
        omega⟩
      have hCast : Fin.castLE hKN v = k := Fin.ext rfl
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [hCast] using hk⟩, hCast⟩
  let otherBase := S.image (Fin.castLE hKM)
  obtain ⟨common, hCommonSource, hCommonOther, _hEnds, _hMatches⟩ := hFullCube S
  rw [hImage] at hCommonSource
  have hCommon : common = newCut := List.append_cancel_right (hCommonSource.symm.trans hLeftWord)
  have hLeftOther : (ws otherBase).toWord = newCut ++ (tail ++ inputTail) := by
    simpa only [otherBase, hCommon] using hCommonOther
  have hOtherBaseBefore (k : Fin Minput) (hk : k ∈ otherBase) : k ≤ otherI := by
    obtain ⟨v, _hv, rfl⟩ := Finset.mem_image.mp hk
    change v.val ≤ i.val
    omega
  have hLeftEq : (signedOcc T i).1 = (signedOcc base i).1 := by
    let value := fun U : Finset (Fin Ns) => (signedOcc U i).1
    have hFace (U : Finset (Fin Ns)) (_hU : U ⊆ T) (k : Fin Ns)
        (hk : k ∈ T \ U) (hNot : ¬k ≤ i) : value (insert k U) = value U :=
      ((hRun.signed.face U k (Finset.mem_sdiff.mp hk).2 i
        (ne_of_lt (lt_of_not_ge hNot))).before_context (lt_of_not_ge hNot)).1
    have h := finite_subset_locality (fun k : Fin Ns => k ≤ i) T value hFace T (Finset.Subset.refl
        _)
    simpa only [base, value] using h
  have hInside : (signedOcc T i).1.length + (signedOcc T i).2.1.length < newCut.length := by
    simp only [newCut, ownHead, corridor, List.length_append]
    omega
  obtain ⟨finalTail, hFinalTail⟩ := hNewCutRetained
  obtain ⟨transferredTail, _hRest, _hCut, _hOldTail, hTransferred⟩ :=
    exists_maximalRankOccurrence_in_common_prefix m n hm hn hbound (r + 1) hCore
      (words T) (words base) newCut finalTail (tail ++ sourceTail)
      (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2
      hFinalTail.symm hLeftWord (hRun.signed.side T i).maximal hInside
  have hSame := hTransferred.eq_of_same_start (words base)
    (signedOcc T i).1 (signedOcc T i).2.1 (transferredTail ++ (tail ++ sourceTail))
    (signedOcc base i).1 (signedOcc base i).2.1 (signedOcc base i).2.2
    (hRun.signed.side base i).maximal (congrArg List.length hLeftEq)
  have hCubeBase := hCube S last
  rw [hImage, hIndex] at hCubeBase
  have hOtherCut : newCut = (os otherBase otherI).1 ++ (os otherBase otherI).2.1 ++ corridor := by
    simpa only [hLeftEq, hSame.2.1, hCubeBase.1, hCubeBase.2.1] using (show
      newCut = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ corridor by rfl)
  have hCubeEmpty := hCube ∅ last
  simp only [Finset.image_empty, hIndex] at hCubeEmpty
  have hOriginalGuard : oldCut = (os ∅ otherI).1 ++ (os ∅ otherI).2.1 ++ lead ++ marker ++
      (H ++ marker) := by
    have h : oldCut = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ lead ++ marker ++
        (H ++ marker) := by
      simp only [oldCut, oldOwn, hEmptyI, List.append_assoc]
    simpa only [hCubeEmpty.1, hCubeEmpty.2.1] using h
  have hCubeSingle := hCube {last} last
  simp only [Finset.image_singleton, hIndex] at hCubeSingle
  have hZero : ((signedOcc ∅ i).2.1.length : ℚ) / (lengths i : ℚ) = cost i false false false := by
    simpa using rank_certification_measure_of_choice hRun.tables (fun _ => false) i
  have hOriginalLong : 78 * lengths i ≤ (signedOcc ∅ i).2.1.length := by
    simpa only [hEmptyI] using (hRun.family.original_bounds i).1
  have hZeroLower : 78 ≤ cost i false false false := by
    rw [← hZero]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos i))).mpr
    exact_mod_cast hOriginalLong
  have hTrueRow := hRun.tables.represents i true ∅ false false (Finset.empty_subset _)
    (by intro k hk; simp) (by intro k hk; simp)
  change ((signedOcc {i} i).2.1.length : ℚ) / (lengths i : ℚ) =
    cost i false true false at hTrueRow
  have hBudget := (hRun.tables.complement_budget i false false).2
  have hTrueUpper : cost i false true false < (n : ℚ) - 48 := by linarith only [hBudget,
      hZeroLower]
  rw [← hTrueRow] at hTrueUpper
  have hNat : ((n - 48 : ℕ) : ℚ) = (n : ℚ) - 48 := by
    rw [Nat.cast_sub (by omega : 48 ≤ n)]
    norm_num
  rw [← hNat] at hTrueUpper
  have hMul := (div_lt_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos i))).mp hTrueUpper
  have hTrueLength : (signedOcc {i} i).2.1.length < (n - 48) * lengths i := by exact_mod_cast hMul
  have hUpperSingle : (signedOcc {i} i).2.1.length ≤ (n - 46) * (signedRoots
      {i} i).toWord.length := by
    rw [(hRun.signed.side {i} i).period_length]
    exact hTrueLength.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hUpperOther : (os {otherI} otherI).2.1.length ≤ (n - 46) * (ors
      {otherI} otherI).toWord.length := by
    simpa only [hCubeSingle.2.1, hCubeSingle.2.2] using hUpperSingle
  have hGuards : marker ++ H ++ marker ++ H ++ marker <:+: corridor :=
    ⟨before, [], by simp only [corridor, List.append_nil, List.append_assoc]⟩
  have hCStart (k : Fin Ns) (hik : i ⋖ k) : newCut.length < (signedOcc T k).1.length := by
    by_contra hNot
    have hWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp (hRun.signed.side T
        k).maximal).2.1
    have hSpanWord : (words T).toWord = (newCut ++ H) ++ (block ++ marker) ++ (after ++
        actualTail) := by
      simpa only [hNewPrefix, tail, List.append_assoc] using hActualTail.symm
    have hSpan : block ++ marker <:+: (signedOcc T k).2.1 :=
      isInfix_of_literal_interval_containment (words T).toWord (newCut ++ H)
        (block ++ marker) (after ++ actualTail) (signedOcc T k).1 (signedOcc T k).2.1
        (signedOcc T k).2.2 hSpanWord hWord (by simp only [List.length_append]; omega)
        (by have h := hCNextEnd k hik; simpa only [List.length_append, Nat.add_assoc] using h)
    obtain ⟨J, hFraction⟩ := (hRun.signed.side T k).fractional
    exact not_periodic_marker_span_in_relator_fraction m n hm hn hbound (r + 1) (by omega) hCore
      a (signedRoots T k) c ha hcan hnot (hRun.signed.side T k).relator hc block H hRotate hBlock
          J
        (hSpan.trans hFraction.isInfix)
  exact corridor_count_of_input_alignment
    hRun hm hn hbound hr hprev Hinput oldPrefix newPrefix inputTail lostPrefix hInput T i
    hActualBound hChanged a c ha hcan hnot hc block H phasePrefix phaseTail
    hRotate hBlock M q l hSpanWord hSpanEnd before after hCore rest
    hOldPrefix Minput ls cs crs ws fs frs fls frrs ss srs os ors ols orrs scs scrs costs edges
    als ars mins cns bits hComparison hFalse hInputNextEnd hInputWord hKN hKM hCube hIndex
    hLeftOther hOtherBaseBefore finalTail hFinalTail hOtherCut hOriginalGuard hUpperOther
    hGuards hCStart

end rank_capped_post_owner_corridor_marker_count_le_four_of_changed_prefix

open rank_capped_post_owner_corridor_marker_count_le_four_of_changed_prefix

include hRun hm hn hbound hr hprev Hinput hCanonical oldPrefix newPrefix sourceTail inputTail
    lostPrefix cap leftTail hSource hInput T i j hNoInterior hSourceRight hLastWhole
    hOriginalCut hActualCut hLeftOnly hRetained hActualBound hChanged testedEnd hHeldEnd a c ha
    hcan hnot hc hAvoid block H phasePrefix phaseTail hRotate hBlock M hPower hWindowEnd in
theorem rank_capped_post_owner_corridor_marker_count_le_four_of_changed_prefix :
    ((Finset.range M).filter (fun k =>
      (signedOcc T i).1.length + (signedOcc T i).2.1.length ≤ phasePrefix.length + k *
          block.length ∧
        phasePrefix.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤
          newPrefix.length)).card ≤ 4 := by
  classical
  let marker := (List.replicate 15 c.toWord).flatten
  let steps := 4
  let slots := (Finset.range M).filter (fun k =>
    (signedOcc T i).1.length + (signedOcc T i).2.1.length ≤ phasePrefix.length + k * block.length ∧
      phasePrefix.length + k * block.length + marker.length ≤ newPrefix.length)
  change slots.card ≤ steps
  by_contra hTooMany
  have hNonempty : slots.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q, hq, hMin⟩ := slots.exists_min_image (fun k : ℕ => k) hNonempty
  have hFar : ∃ l ∈ slots, q + steps ≤ l := by
    by_contra hNone
    have hSubset : slots ⊆ (Finset.range steps).image (fun k => q + k) := by
      intro l hl
      have hlo := hMin l hl
      have hhi : l < q + steps := by
        by_contra hNot
        exact hNone ⟨l, hl, by omega⟩
      exact Finset.mem_image.mpr ⟨l - q, Finset.mem_range.mpr (by omega), by omega⟩
    have hCard := Finset.card_le_card hSubset
    rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h), Finset.card_range]
        at hCard
    omega
  obtain ⟨l, hl, hql⟩ := hFar
  have hQ := Finset.mem_filter.mp hq
  have hL := Finset.mem_filter.mp hl
  have hQLt : q + steps < M := by have := Finset.mem_range.mp hL.1; omega
  let phaseBefore := phasePrefix ++ (List.replicate q block).flatten
  let span := (List.replicate steps block).flatten ++ marker
  let phaseAfter := H ++ (List.replicate (M - q - steps - 1) block).flatten ++ phaseTail
  have hSpanWord : (words T).toWord = phaseBefore ++ span ++ phaseAfter := by
    rw [hPower]
    exact repeated_marker_cut block marker H phasePrefix phaseTail hBlock M q steps hQLt
  have hMarkerLength : marker.length ≤ block.length := by
    change (List.replicate 15 c.toWord).flatten.length ≤ block.length
    rw [hBlock, List.length_append]
    omega
  have hSpanEnd : phaseBefore.length + span.length ≤ newPrefix.length := by
    have hMul := Nat.mul_le_mul_right block.length hql
    simp only [phaseBefore, span, List.length_append, PowerRemainder.length_flatten_replicate]
    rw [Nat.add_mul] at hMul
    omega
  have hSpanTestEnd : phaseBefore.length + span.length ≤ testedEnd := by
    have hMul := Nat.mul_le_mul_right block.length (show q + steps + 1 ≤ M by omega)
    simp only [phaseBefore, span, List.length_append, PowerRemainder.length_flatten_replicate]
    simp only [Nat.add_mul, Nat.one_mul] at hMul ⊢
    omega
  let ownHead := (signedOcc T i).1 ++ (signedOcc T i).2.1
  have hOwnLength : ownHead.length = (signedOcc T i).1.length + (signedOcc T i).2.1.length := by
    simp only [ownHead, List.length_append]
  have hRetainedCopy := hRetained
  obtain ⟨actualTail, hActualTail⟩ := hRetainedCopy
  have hOwnWord : (words T).toWord = ownHead ++ (cap ++ leftTail) ++ actualTail := by
    simpa only [ownHead, hActualCut, List.append_assoc] using hActualTail.symm
  obtain ⟨before, hBefore⟩ := List.prefix_of_prefix_length_le
    (show ownHead <+: (words T).toWord from
      ⟨cap ++ leftTail ++ actualTail, by simpa only [List.append_assoc] using hOwnWord.symm⟩)
    (show phaseBefore <+: (words T).toWord from
      ⟨span ++ phaseAfter, by simpa only [List.append_assoc] using hSpanWord.symm⟩)
    (by simp only [phaseBefore, List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  have hTailWord : (cap ++ leftTail) ++ actualTail = (before ++ span) ++ phaseAfter := by
    apply List.append_cancel_left (as := ownHead)
    simpa only [← hBefore, List.append_assoc] using hOwnWord.symm.trans hSpanWord
  have hBeforeSpan : (before ++ span).length ≤ (cap ++ leftTail).length := by
    have hBeforeLength := congrArg List.length hBefore
    have hPrefixLength := congrArg List.length hActualCut
    simp only [List.length_append, ownHead] at hBeforeLength hPrefixLength ⊢
    omega
  obtain ⟨after, hAfter⟩ := List.prefix_of_prefix_length_le
    (show before ++ span <+: (cap ++ leftTail) ++ actualTail from ⟨phaseAfter, hTailWord.symm⟩)
    (List.prefix_append (cap ++ leftTail) actualTail) hBeforeSpan
  have hCapTail : cap ++ leftTail = before ++ span ++ after := by
    simpa only [List.append_assoc] using hAfter.symm
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hcPos : 0 < c.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) c hc).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hMarkerPos : 0 < marker.length := by
    simp only [marker, PowerRemainder.length_flatten_replicate]
    omega
  have hFirstCut : cap ++ leftTail = before ++ marker ++ H ++ marker ++
      (H ++ block ++ block ++ marker ++ after) := by
    simpa only [span, steps, hBlock, marker, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hCapTail
  obtain ⟨rest, hCapRest, _hRestNe, hLeftTail⟩ := second_guard_retained_after_avoiding_prefix
    cap leftTail before marker H marker (H ++ block ++ block ++ marker ++ after) hFirstCut hAvoid
  let oldOwn := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
  let lead := lostPrefix ++ rest ++ H
  let corridor := before ++ marker ++ H ++ marker ++ H ++ marker
  let tail := H ++ block ++ marker ++ after
  let oldCut := oldOwn ++ lead ++ marker ++ H ++ marker
  let newCut := ownHead ++ corridor
  have hOldPrefix : oldPrefix = oldCut ++ tail := by
    simpa only [oldCut, oldOwn, lead, tail, hLeftTail, hBlock, marker, List.append_assoc] using
        hOriginalCut
  have hNewPrefix : newPrefix = newCut ++ tail := by
    have h := congrArg (fun t => ownHead ++ t ++ H ++ marker ++ H ++ marker ++ tail) hCapRest
    have h' : newPrefix = (ownHead ++ cap ++ rest ++ H ++ marker ++ H ++ marker ++ tail) := by
      simpa only [ownHead, tail, hLeftTail, hBlock, marker, List.append_assoc] using hActualCut
    have hCap : ownHead ++ cap ++ rest ++ H ++ marker ++ H ++ marker ++ tail = newCut ++ tail := by
      simpa only [newCut, corridor, List.append_assoc] using h
    exact h'.trans hCap
  have hNewPhase : newCut = phaseBefore ++ block ++ block ++ marker := by
    simpa only [newCut, corridor, hBlock, marker, List.append_assoc] using
      congrArg (fun t => t ++ marker ++ H ++ marker ++ H ++ marker) hBefore
  have hNewCutRetained : newCut <+: (words T).toWord := by
    exact (show newCut <+: newPrefix from ⟨tail, hNewPrefix.symm⟩).trans hRetained
  have hStrict : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < oldPrefix.length := by
    have h := congrArg List.length hOldPrefix
    simp only [oldCut, oldOwn, List.length_append] at h
    omega
  have hij : i < j := by
    by_contra hNot
    have hStarts := hRun.family.ordered.monotone (show j ≤ i by omega)
    omega
  let base := T.filter (fun k => k ≤ i)
  have hSubset : base ⊆ T := Finset.filter_subset _ _
  have hBaseBefore (k : Fin Ns) (hk : k ∈ base) : k ≤ i := (Finset.mem_filter.mp hk).2
  have hLater (k : Fin Ns) (hk : k ∈ T) (hkBase : k ∉ base) : i < k := by
    rcases hNoInterior k hk with hki | hjk
    · exact False.elim (hkBase (Finset.mem_filter.mpr ⟨hk, hki⟩))
    · exact hij.trans_le hjk
  have hCNextEnd (k : Fin Ns) (hik : i ⋖ k) :
      newCut.length + H.length + block.length + marker.length ≤
        (signedOcc T k).1.length + (signedOcc T k).2.1.length := by
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
    have hkj : k ≤ j := by change i.val + 1 = k.val at hStep; change i.val < j.val at hij; omega
    rcases lt_or_eq_of_le hkj with hkj | rfl
    · have hCross : oldPrefix.length ≤ (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length := by
        by_contra hNot
        exact not_le_of_gt hik.lt (hLastWhole k (by omega))
      have hEnd := rank_original_right_crosser_reaches_retained_prefix_at_winner_mask hRun
        hm hn hbound hCore base T k hSubset
        (fun v hv => (hBaseBefore v hv).trans_lt hik.lt)
        (fun v hv hvBase => by
          rcases hNoInterior v hv with hvi | hjv
          · exact False.elim (hvBase (Finset.mem_filter.mpr ⟨hv, hvi⟩))
          · exact hkj.trans_le hjv)
        oldPrefix newPrefix sourceTail hSource (by simpa only [base] using hLeftOnly) hRetained
            hCross
      have h := congrArg List.length hNewPrefix
      simp only [tail, List.length_append] at h
      omega
    · have hLength : block.length = marker.length + H.length := by
        simpa only [List.length_append] using congrArg List.length hBlock
      simp only [hNewPhase, span, steps, List.length_append,
        PowerRemainder.length_flatten_replicate] at hSpanTestEnd ⊢
      omega
  have hSelf := canonical_word_has_winner_self_replay m n hm hn hbound r hr triangles hprev Hinput
      hCanonical
  obtain ⟨_, _, Minput, ls, cs, crs, ws, fs, frs, fls, frrs, ss, srs,
      os, ors, ols, orrs, scs, scrs, costs, edges, als, ars, mins, cns, bits, hComparison, _⟩ :=
    (isRankWinnerOutput_iff n (r + 1) Hinput Hinput).mp hSelf
  have hPrevious : ∀ q, q ≤ (r + 1) - 1 → RankConstructionHypotheses m n q triangles :=
    fun q hq => hprev q (by omega)
  exact corridor_count_of_source_decisions
    hRun hm hn hbound hr hprev Hinput hCanonical oldPrefix newPrefix sourceTail inputTail
    lostPrefix hSource hInput T i hLastWhole hLeftOnly hActualBound hChanged a c
    ha hcan hnot hc block H phasePrefix phaseTail hRotate hBlock M q l hSpanWord hSpanEnd
    actualTail hActualTail
    before after hCore hMarkerPos rest hOldPrefix hNewPrefix hNewCutRetained hBaseBefore
    hCNextEnd Minput ls cs crs ws fs frs fls frrs ss srs os ors ols orrs scs scrs costs edges
    als ars mins cns bits hComparison hPrevious

end
end ActualPrefixStop

end BurnsideX.Proof
