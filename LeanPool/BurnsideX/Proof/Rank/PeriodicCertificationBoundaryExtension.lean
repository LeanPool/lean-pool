/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicCertificationOriginalLabels
public import LeanPool.BurnsideX.Proof.Turns.LongPrefixBoundaryMaximality
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder
public import LeanPool.BurnsideX.ART.Word.OffsetPeriodicGuard

/-! # The actual eligible next mark in six copies, including a cut final translate -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Translate the actual b78 prefix before the sixth-copy boundary and
extend it at the SAME start/root. Maximal overlap bounds every intervening
label inside the power, so inverse physical translation proves adjacency. -/
theorem exists_period_one_next_large_original_label_in_six_copies
    {m n s J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    (hFamily : RankCertificationFamilyHypotheses m n s J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (ha : 0 < a.toWord.length) (hN : 6 ≤ N)
    (first previous last : Fin J) (b : FreeGroup (Fin m))
    (hRoot : familyRoots ∅ first = b)
    (hleft : P.length < (familyOcc ∅ first).1.length)
    (hright : (familyOcc ∅ first).1.length + (familyOcc ∅ first).2.1.length <
      P.length + N * a.toWord.length)
    (hbig : 79 * b.toWord.length ≤ (familyOcc ∅ first).2.1.length)
    (hsharp : (familyOcc ∅ first).2.1.length < a.toWord.length + b.toWord.length)
    (hnear : (familyOcc ∅ first).1.length ≤ P.length + a.toWord.length)
    (hThreeSteps : (familyOcc ∅ last).1.length = (familyOcc ∅ first).1.length + 3 * a.toWord.length)
    (hLastStep : (familyOcc ∅ last).1.length = (familyOcc ∅ previous).1.length + a.toWord.length)
    (hAdjacent : last.val = previous.val + 1) :
    ∃ j : Fin J, j.val = last.val + 1 ∧ familyRoots ∅ j = b ∧
      (List.replicate 78 b.toWord).flatten <+: (familyOcc ∅ j).2.1 ∧
      (familyOcc ∅ j).1.length = (familyOcc ∅ last).1.length + a.toWord.length ∧
      (familyOcc ∅ j).1.length + 78 * b.toWord.length < P.length + N * a.toWord.length := by
  have hactive (i : Fin J) : i ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hmax (i : Fin J) : IsMaximalRankOccurrence n s A
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal i (hactive i)
  have hs : 0 < s := ((isMaximalRankOccurrence_iff n s A _ _ _).mp (hmax first)).1
  have hb : b ^ n ∈ relators n s := by
    simpa only [hRoot] using (hFamily.stage ∅).relator first (hactive first)
  have hbpos : 0 < b.toWord.length := List.length_pos_iff.mpr (fun hz =>
    (root_properties_of_pow_mem_relators n s (by omega) hs b hb).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz))
  obtain ⟨K, hFrac⟩ := (hFamily.stage ∅).fractional first (hactive first)
  have hu : (familyOcc ∅ first).2.1 <+: (List.replicate K b.toWord).flatten := by
    simpa only [hRoot] using hFrac
  obtain ⟨tailU, huSplit, _hTailLength⟩ := exists_original_periodic_guard_at_offset
    b.toWord (familyOcc ∅ first).2.1 K 0 78 1 hu (by simpa only [show 0 + 78 + 1 = 79 from rfl]
        using hbig)
  simp only [List.replicate_zero, List.flatten_nil, List.nil_append] at huSplit
  have hmarkword := ((isMaximalRankOccurrence_iff n s A _ _ _).mp (hmax first)).2.1
  obtain ⟨P₀, Q₀, hL, hR, hlocal⟩ := exists_pieces_of_literal_interval_containment A.toWord
    (familyOcc ∅ first).1 (familyOcc ∅ first).2.1 (familyOcc ∅ first).2.2 P
      (List.replicate N a.toWord).flatten Q hmarkword hword hleft.le
      (by simpa only [PowerRemainder.length_flatten_replicate] using hright.le)
  have hLlen := congrArg List.length hL
  have hlocalLen := congrArg List.length hlocal
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLlen hlocalLen
  have hP₀ : P₀ ≠ [] := by intro hz; simp only [hz, List.length_nil] at hLlen; omega
  have hQ₀ : Q₀ ≠ [] := by intro hz; simp only [hz, List.length_nil] at hlocalLen; omega
  let t := P₀.length + 4 * a.toWord.length
  have hSix : 6 * a.toWord.length ≤ N * a.toWord.length := Nat.mul_le_mul_right _ hN
  have hFit : t + 78 * b.toWord.length < N * a.toWord.length := by dsimp only [t]; omega
  have hPhase : P₀.length % a.toWord.length = t % a.toWord.length := by
    dsimp only [t]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
        Nat.mod_mod]
  have hshortword : (List.replicate N a.toWord).flatten =
      P₀ ++ (List.replicate 78 b.toWord).flatten ++ (tailU ++ Q₀) := by
    rw [huSplit] at hlocal
    simpa only [List.append_assoc] using hlocal
  obtain ⟨P', Q', hnewword, hP'len, hLast, _hNext⟩ :=
    exists_periodic_occurrence_translation_with_neighbors (List.replicate N a.toWord).flatten
      P₀ (List.replicate 78 b.toWord).flatten (tailU ++ Q₀) a.toWord.length t
      (hasPeriod_flatten_replicate _ _) hshortword hP₀ (by
        intro hz
        have hlen := congrArg List.length hz
        have hQpos := List.length_pos_iff.mpr hQ₀
        simp only [List.length_append, List.length_nil] at hlen
        omega) hPhase (by dsimp only [t]; omega)
      (by simpa only [PowerRemainder.length_flatten_replicate] using hFit)
  have hP' : P' ≠ [] := by
    intro hz
    simp only [hz, List.length_nil] at hP'len
    dsimp only [t] at hP'len
    omega
  have hPrevious : ((familyOcc ∅ first).1).getLast? = (P ++ P').getLast? := by
    simpa only [hL, List.getLast?_append_of_ne_nil P hP₀, List.getLast?_append_of_ne_nil P hP']
        using hLast
  have hWordNew : A.toWord = (P ++ P') ++ (List.replicate 78 b.toWord).flatten ++ (Q' ++ Q) := by
    rw [hword, hnewword]
    simp only [List.append_assoc]
  have hPrefix : (List.replicate 78 b.toWord).flatten <+: (familyOcc ∅ first).2.1 :=
    ⟨tailU, huSplit.symm⟩
  obtain ⟨w, T, Jb, hnew, hperiod, hprefix⟩ :=
    exists_maximal_rank_occurrence_of_long_prefix_at_same_left_letter m n hm hn hbound s hs hprev
      A A (familyOcc ∅ first).1 (familyOcc ∅ first).2.1 (familyOcc ∅ first).2.2
      (List.replicate 78 b.toWord).flatten (P ++ P') (Q' ++ Q) (hmax first) b hb K hu hPrefix
      (by simp only [PowerRemainder.length_flatten_replicate]; omega) hPrevious hWordNew
  have hlong : 78 * b.toWord.length ≤ w.length := by
    simpa only [PowerRemainder.length_flatten_replicate] using hprefix.length_le
  obtain ⟨j, hj, _hUnique⟩ := exists_unique_rank_certification_label_index
    (by omega : 16 ≤ n) hFamily ((P ++ P', w, T)) b Jb hnew hb hperiod hlong
  have hJbody : (familyOcc ∅ j).2.1 = w := congrArg (fun z => z.2.1) hj.1
  have hJstart : (familyOcc ∅ j).1.length = (familyOcc ∅ last).1.length + a.toWord.length := by
    have hjleft := congrArg (fun z => z.1.length) hj.1
    simp only [List.length_append] at hjleft
    dsimp only [t] at hP'len
    omega
  have hJFit : (familyOcc ∅ j).1.length + 78 * b.toWord.length < P.length + N *
      a.toWord.length := by
    have hjleft := congrArg (fun z => z.1.length) hj.1
    simp only [List.length_append] at hjleft
    omega
  have hLastJ : last < j := hFamily.ordered.lt_iff_lt.mp (by omega)
  have hAdjacentNew : j.val = last.val + 1 := by
    by_contra hne
    have hgap : last.val + 1 < j.val := by change last.val < j.val at hLastJ; omega
    let k : Fin J := ⟨last.val + 1, by omega⟩
    have hLastK : last < k := by change last.val < last.val + 1; omega
    have hKJ : k < j := by change last.val + 1 < j.val; exact hgap
    have hstartK := hFamily.ordered hLastK
    have hendK := hFamily.ordered hKJ
    change (familyOcc ∅ last).1.length < (familyOcc ∅ k).1.length at hstartK
    change (familyOcc ∅ k).1.length < (familyOcc ∅ j).1.length at hendK
    obtain ⟨Kk, hFracK⟩ := (hFamily.stage ∅).fractional k (hactive k)
    have he := ((hmax k).end_le_start_add_sixteen m n hm hn hbound s hs hprev A
      (familyOcc ∅ k).1 (familyOcc ∅ k).2.1 (familyOcc ∅ k).2.2
      (P ++ P') w T hnew (familyRoots ∅ k) b
      ((hFamily.stage ∅).relator k (hactive k)) hb Kk Jb hFracK hperiod (by
        simpa only [hj.1] using hendK)).2
    have hJleft : (familyOcc ∅ j).1 = P ++ P' := congrArg (fun z => z.1) hj.1
    rw [← hJleft] at he
    have hKright : (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length <
        P.length + N * a.toWord.length := by omega
    have hKleft : P.length < (familyOcc ∅ k).1.length := by omega
    have hcutK : a.toWord.length < (familyOcc ∅ k).1.length - P.length := by omega
    have hphaseK : ((familyOcc ∅ k).1.length - P.length) % a.toWord.length =
        ((familyOcc ∅ k).1.length - P.length - a.toWord.length) % a.toWord.length := by
      conv_lhs => rw [← Nat.sub_add_cancel hcutK.le]
      simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    obtain ⟨k', _hbody, _hroot, _hlen, hpos⟩ :=
      exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily
        a P Q N hword k hKleft hKright
        ((familyOcc ∅ k).1.length - P.length - a.toWord.length) (by omega) (by omega) hphaseK
    have hprevK : previous < k' := hFamily.ordered.lt_iff_lt.mp (by omega)
    have hKlast : k' < last := hFamily.ordered.lt_iff_lt.mp (by omega)
    change previous.val < k'.val at hprevK
    change k'.val < last.val at hKlast
    omega
  exact ⟨j, hAdjacentNew, hj.2, by simpa only [hJbody] using hprefix, hJstart, hJFit⟩

end BurnsideX.Proof
