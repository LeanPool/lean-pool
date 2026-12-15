/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicOverlapSum
public import LeanPool.BurnsideX.Proof.Rank.PowerFractionalPeriodTurn
public import LeanPool.BurnsideX.Proof.Rank.PowerShortMarkCases
public import LeanPool.BurnsideX.ART.Word.PeriodicRelocation

/-! # The common positioned mark for the two local greedy branches -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: periodic placement and maximal prolongation of a raw oversized
occurrence, with one common positioned mark for both subsequent length cases. -/
theorem exists_rank_greedy_positioned_mark (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (_hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (M : ℕ) (_hM : 1 ≤ M) (hlarge : HasLargeRankPower n (r + 1) ((n : ℚ) - 138) (B ^ M)) :
    ∃ A : FreeGroup (Fin m), ∃ X Y L u R : List (Fin m × Bool),
      ∃ N : ℕ, ∃ a : FreeGroup (Fin m), ∃ J : ℕ,
        RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J := by
  have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hB' : IsCyclicallyCanonical n ((r + 1) - 1) B := by
    simpa only [Nat.add_sub_cancel] using hB
  have hBword : B.toWord ≠ [] := fun h =>
    (hB.ne_one (by omega)) (FreeGroup.toWord_eq_nil_iff.mp h)
  have hBpos : 0 < B.toWord.length := List.length_pos_iff.mpr hBword
  obtain ⟨b, _, _, hb, K, v, hperiod, hvB, hlargeV⟩ :=
    (hasLargeRankPower_iff n (r + 1) ((n : ℚ) - 138) (B ^ M)).mp hlarge
  rw [word_pow_of_cyclicallyReduced B hB.cyclicallyReduced M] at hvB
  have hvShort := new_relator_overlap_lt_two_nonprimitive_periods m n hm hn hbound
    (r + 1) (by omega) hprevCore B b hB' hnon hb M K v hvB hperiod
  have hvThree := infix_three_copies_of_length_le_two B.toWord v M hvB hvShort.le
  obtain ⟨P, Q, hPQ⟩ := hvThree
  have hlen (k : ℕ) : (List.replicate k B.toWord).flatten.length = k * B.toWord.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  have hPQlen := congrArg List.length hPQ
  simp only [List.length_append, hlen] at hPQlen
  obtain ⟨A, X, Y, hA, hword⟩ := exists_canonical_thirty_copy_window
    m n hm hn hbound r hr (hprev r le_rfl).toRankCoreHypotheses B hB
  have hblocks (i j k : ℕ) (hijk : i + j + k = 30) :
      A.toWord = (X ++ (List.replicate i B.toWord).flatten) ++
        (List.replicate j B.toWord).flatten ++ ((List.replicate k B.toWord).flatten ++ Y) := by
    rw [hword, ← hijk, List.replicate_add, List.flatten_append,
      List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  let Lraw := X ++ (List.replicate 3 B.toWord).flatten ++ P
  let Rraw := Q ++ (List.replicate 24 B.toWord).flatten ++ Y
  have hraw : A.toWord = Lraw ++ v ++ Rraw := by
    calc
      _ = (X ++ (List.replicate 3 B.toWord).flatten) ++
          (List.replicate 3 B.toWord).flatten ++ ((List.replicate 24 B.toWord).flatten ++ Y) :=
        hblocks 3 3 24 (by omega)
      _ = (X ++ (List.replicate 3 B.toWord).flatten) ++
          (P ++ v ++ Q) ++ ((List.replicate 24 B.toWord).flatten ++ Y) :=
        congrArg (fun w => (X ++ (List.replicate 3 B.toWord).flatten) ++
          w ++ ((List.replicate 24 B.toWord).flatten ++ Y)) hPQ.symm
      _ = _ := by simp only [Lraw, Rraw, List.append_assoc]
  obtain ⟨b₀, K₀, hb₀, hblen₀, hvpre⟩ := exists_aligned_rank_period
    m n hm hn hbound (r + 1) (by omega) hprevCore b hb v K hperiod
  have h16 : 16 * b₀.toWord.length ≤ v.length := by
    have hnQ : (491 : ℚ) ≤ n := by exact_mod_cast hbound
    have hnonneg : (0 : ℚ) ≤ b.toWord.length := Nat.cast_nonneg _
    have h16Q : (16 : ℚ) * b.toWord.length < v.length := by
      have hthreshold : (16 : ℚ) ≤ (n : ℚ) - 138 := by linarith only [hnQ]
      exact (mul_le_mul_of_nonneg_right hthreshold hnonneg).trans_lt hlargeV
    rw [hblen₀]
    exact_mod_cast h16Q.le
  obtain ⟨L, u, R, a, J, hmax, ha, huPeriod, halen, hstart, hend, hvu⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound
      (r + 1) (by omega) hprevCore A Lraw v Rraw hraw b₀ hb₀ K₀ hvpre h16
  have hmaxword := ((isMaximalRankOccurrence_iff n (r + 1) A L u R).mp hmax).2.1
  have hnoTwo : ¬(List.replicate 2 B.toWord).flatten <:+: u := by
    intro htwo
    have hshort := new_relator_overlap_lt_two_nonprimitive_periods m n hm hn hbound
      (r + 1) (by omega) hprevCore B a hB' hnon ha 2 J
        (List.replicate 2 B.toWord).flatten (List.infix_refl _) (htwo.trans huPeriod.isInfix)
    rw [hlen] at hshort
    omega
  have hLraw : Lraw.length = X.length + 3 * B.toWord.length + P.length := by
    simp only [Lraw, List.length_append, hlen]
  have hLlower : X.length + B.toWord.length < L.length := by
    by_contra hnot
    have hctx := hblocks 1 2 27 (by omega)
    have hone : (List.replicate 1 B.toWord).flatten = B.toWord := by
      simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    rw [hone] at hctx
    apply hnoTwo
    apply isInfix_of_literal_interval_containment A.toWord
      (X ++ B.toWord) (List.replicate 2 B.toWord).flatten
      ((List.replicate 27 B.toWord).flatten ++ Y) L u R hctx hmaxword
    · simp only [List.length_append]; omega
    · simp only [List.length_append, hlen]; omega
  have hRupper : L.length + u.length < X.length + 8 * B.toWord.length := by
    by_contra hnot
    apply hnoTwo
    apply isInfix_of_literal_interval_containment A.toWord
      (X ++ (List.replicate 6 B.toWord).flatten) (List.replicate 2 B.toWord).flatten
      ((List.replicate 22 B.toWord).flatten ++ Y) L u R
        (hblocks 6 2 22 (by omega)) hmaxword
    · simp only [List.length_append, hlen]; omega
    · simp only [List.length_append, hlen]; omega
  have huB : u <:+: (List.replicate 30 B.toWord).flatten :=
    isInfix_of_literal_interval_containment A.toWord L u R X
      (List.replicate 30 B.toWord).flatten Y hmaxword hword
        (by omega) (by rw [hlen]; omega)
  have huShort := new_relator_overlap_lt_two_nonprimitive_periods m n hm hn hbound
    (r + 1) (by omega) hprevCore B a hB' hnon ha 30 J u huB huPeriod.isInfix
  obtain ⟨L₀, c, hL⟩ : ∃ L₀ : List (Fin m × Bool), ∃ c, L = L₀ ++ [c] := by
    induction L using List.reverseRecOn with
    | nil => simp only [List.length_nil] at hLlower; omega
    | append_singleton L₀ c _ => exact ⟨L₀, c, rfl⟩
  have hmaxlen := congrArg List.length hmaxword
  have hwordlen := congrArg List.length hword
  simp only [List.length_append, hlen] at hmaxlen hwordlen
  obtain ⟨d, R₀, hR⟩ : ∃ d, ∃ R₀ : List (Fin m × Bool), R = d :: R₀ := by
    cases R with
    | nil => simp only [List.length_nil] at hmaxlen; omega
    | cons d R₀ => exact ⟨d, R₀, rfl⟩
  have hLlen := congrArg List.length hL
  simp only [List.length_append, List.length_singleton] at hLlen
  have hextWord : A.toWord = L₀ ++ ([c] ++ u ++ [d]) ++ R₀ := by
    rw [hmaxword, hL, hR]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hext : [c] ++ u ++ [d] <:+: (List.replicate 30 B.toWord).flatten :=
    isInfix_of_literal_interval_containment A.toWord L₀ ([c] ++ u ++ [d]) R₀ X
      (List.replicate 30 B.toWord).flatten Y hextWord hword (by omega)
        (by simp only [List.length_append, List.length_singleton, hlen]; omega)
  obtain ⟨X', L', R', N, hN, hwindow, hnew, hleft, hright, hsecond, hsecond', hlast⟩ :=
    exists_second_copy_relocation B.toWord X Y A.toWord u c d hBword hword huShort hext
  have hmax' : IsMaximalRankOccurrence n (r + 1) A L' u R' := by
    apply hmax.of_same_neighbors m n hm hn hbound (r + 1) hprevCore A A L u R L' R' hnew
    · rw [hL, List.getLast?_concat]
      exact hleft.symm
    · rw [hR]
      exact hright.symm
  have hlargeU : ((n : ℚ) - 138) * (a.toWord.length : ℚ) < (u.length : ℚ) := by
    rw [halen, hblen₀]
    have hlength : (v.length : ℚ) ≤ u.length := by exact_mod_cast hvu.length_le
    exact hlargeV.trans_le hlength
  exact ⟨A, X', Y, L', u, R', N, a, J,
    hA, hwindow, hN, hmax', ha, huPeriod, hlargeU, ⟨hsecond, hsecond'⟩, hlast, by omega⟩

/-- Higher: the common independent-shift configuration or source Case 2,
when the chosen maximal body fits within one period. The fallback bound is
169, which also bounds the fractional-period fallback. -/
theorem rank_greedy_outcome_of_short_periodic_mark (m n : ℕ)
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
    (hshort : u.length ≤ B.toWord.length) :
    ∃ C : FreeGroup (Fin m),
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) B)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) C) ∧
      ((IsCyclicallyCanonical n r C ∧ rankCyclicOccurrenceCost n (r + 1) C +
          ((n : ℚ) - 490) ≤ rankCyclicOccurrenceCost n (r + 1) B) ∨
        (C ∈ canonicalWords n r ∧
          ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
              ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
            ¬HasLargeRankPower n (r + 1) 169 C))) := by
  have hane : a.toWord ≠ [] := fun h =>
    (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) a hmark.relator).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨k, b, hb, hbshort, hdecomp⟩ :=
    PowerRemainder.exists_of_prefix_power a.toWord u hane J hmark.fractional
  by_cases hk : n + 15 ≤ k
  · exact rank_short_greedy_outcome_of_long_positive_remainder m n hm hn hbound r hr triangles
      hprev hcore
      B A hB hnon X Y L u R N a J hmark hshort k b hb hbshort hdecomp hk
  · exact rank_short_greedy_outcome_of_short_complement m n hm hn hbound r hr triangles hprev hcore
      B A hB hnon X Y L u R N a J hmark hshort k b hb hbshort hdecomp (by omega)

/-- Higher: the common independent-shift configuration or source Case 3,
when a one-period prefix of the chosen maximal body is normalized and turned.
The truncation costs one period in the lower bound on the marked rotation. -/
theorem rank_greedy_outcome_of_long_periodic_mark (m n : ℕ)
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
    (hlong : B.toWord.length < u.length) :
    ∃ C : FreeGroup (Fin m),
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) B)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) C) ∧
      ((IsCyclicallyCanonical n r C ∧ rankCyclicOccurrenceCost n (r + 1) C +
          ((n : ℚ) - 490) ≤ rankCyclicOccurrenceCost n (r + 1) B) ∨
        (C ∈ canonicalWords n r ∧
          ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
              ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
            ¬HasLargeRankPower n (r + 1) 169 C))) := by
  have hprevCore : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hmaxword := ((isMaximalRankOccurrence_iff n (r + 1) A L u R).mp hmark.maximal).2.1
  have huB : u <:+: (List.replicate N B.toWord).flatten :=
    isInfix_of_literal_interval_containment A.toWord L u R X
      (List.replicate N B.toWord).flatten Y hmaxword hmark.word
      (by have h := hmark.second_start.1; omega)
      (by
        have h := hmark.interior_end
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
          nsmul_eq_mul, Nat.cast_id]
        omega)
  have hsum := new_relator_prefix_overlap_lt_sum_periods m n (r + 1)
    (by omega) (by omega) B a hB.cyclicallyReduced hnon hmark.relator N J u huB hmark.fractional
  obtain ⟨P, Q, hcut, hprefix⟩ := exists_cyclic_cut_prefix_of_long_factor
    B.toWord u N huB (by omega)
  let D := FreeGroup.mk (B.toWord.rotate P.length)
  have hD : D.toWord = Q ++ P := by
    rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate B.toWord hB.cyclicallyReduced P.length).isReduced.reduce_eq,
      hcut, List.rotate_append_length_eq]
  have hDlen : D.toWord.length = B.toWord.length := by
    rw [hD, hcut, List.length_append, List.length_append, Nat.add_comm]
  have hDcan : IsCyclicallyCanonical n r D :=
    IsCyclicallyCanonical.rotate_of_core m n hm hn hbound r hprevCore hB P.length
  have hDu : D.toWord <+: u := by rw [hD]; exact hprefix
  have hDlarge : ((n : ℚ) - 139) * (a.toWord.length : ℚ) < (D.toWord.length : ℚ) := by
    have hsumQ : (u.length : ℚ) < (B.toWord.length : ℚ) + a.toWord.length := by
      exact_mod_cast hsum
    have hlarge := hmark.large
    rw [hDlen]
    linarith only [hsumQ, hlarge]
  have hBD : IsConj B D := by
    simpa only [FreeGroup.mk_toWord] using mk_rotate_isConj B.toWord P.length
  have hconj :=
    (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))).map_isConj hBD
  have hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
    fun h => hnon (pow_mem_of_quotient_isConj _ B D n hconj h)
  obtain ⟨C, hDC, hout⟩ := exists_rank_fractional_period_greedy_turn
    m n hm hn hbound r hr triangles hprev hcore B A hB hnon X Y L u R N a J hmark hlong
      P.length D rfl hDcan hDnon (hDu.trans hmark.fractional) hDlarge
  exact ⟨C, hconj.trans hDC, hout⟩

end BurnsideX.Proof
