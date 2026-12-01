/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.PeriodicScan
public import LeanPool.BurnsideX.Proof.Rank.PeriodicCertificationStoppingCut
public import LeanPool.BurnsideX.Proof.Semicanonical.MatchedWindowWinnerDecisions
public import LeanPool.BurnsideX.Proof.Turns.PeriodicInteriorMaximality

/-! # Actual winner choices in equal periodic source windows

The target is an arbitrary supplied actual run whose source contains fifteen
literal ambient periods. Its external contexts need no current canonicality.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A successful actual scan through equal successor tables has at most
two rows when its first threshold is high. The terminal-low witness and
the actual next-label terminal test are both retained in this statement. -/
theorem rank_terminal_low_scan_length_le_two_of_matching_tables
    {m n r N : ℕ} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 30 ≤ n) (sequence : ℕ → Bool) (hFirstHigh : sequence 1 = true)
    {start t : ℕ} {hstart : start + 1 < N} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0) g mask W)
    (hNext : start + t + 1 < N)
    (hRows : ∀ i : Fin N, start + 1 ≤ i.val → i.val ≤ start + t →
      ∀ l o q, cost i l o q = cost ⟨start + 1, hstart⟩ l o q)
    (hLow : ((signedOcc mask ⟨start + t, hScan.end_bound⟩).2.1.length : ℚ) /
      lengths ⟨start + t, hScan.end_bound⟩ ≤
        ((n / 2 : ℕ) : ℚ) + 46 + (if sequence t then 31 else 0)) : t ≤ 2 := by
  let low : ℚ := ((n / 2 : ℕ) : ℚ) + 46
  let high : ℚ := low + 31
  let first : Fin N := ⟨start + 1, hstart⟩
  let idx (q : ℕ) (hq : q ≤ t) : Fin N :=
    ⟨start + q, Nat.lt_of_le_of_lt (Nat.add_le_add_left hq start) hScan.end_bound⟩
  have current (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) :
      ((signedOcc mask (idx q hqt)).2.1.length : ℚ) / lengths (idx q hqt) =
        cost first (g (start + q - 1)) (g (start + q)) (g (start + q + 1)) := by
    have h := rank_certification_measure_of_choice hTables g (idx q hqt)
    rw [← hScan.mask_eq] at h
    exact h.trans (hRows (idx q hqt) (Nat.add_le_add_left hq start)
      (Nat.add_le_add_left hqt start) _ _ _)
  have flipped (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) (hqNext : start + q + 1 < N) :
      ((signedOcc
          (if (⟨start + q + 1, hqNext⟩ : Fin N) ∈ mask then mask.erase ⟨start + q + 1, hqNext⟩
            else insert ⟨start + q + 1, hqNext⟩ mask)
          (idx q hqt)).2.1.length : ℚ) / lengths (idx q hqt) =
        cost first (g (start + q - 1)) (g (start + q)) (!(g (start + q + 1))) := by
    have h := rank_certification_measure_after_next_choice_toggle hTables g
      (idx q hqt) ⟨start + q + 1, hqNext⟩ rfl
    rw [← hScan.mask_eq] at h
    exact h.trans (hRows (idx q hqt) (Nat.add_le_add_left hq start)
      (Nat.add_le_add_left hqt start) _ _ _)
  have row (q : ℕ) (hq : 1 ≤ q) (hqt : q < t) :
      cost first (g (start + q - 1)) (g (start + q)) (g (start + q + 1)) ≤
          low + (if sequence q then 31 else 0) ∧
        low + (if sequence q then 31 else 0) <
          cost first (g (start + q - 1)) (g (start + q)) (!(g (start + q + 1))) := by
    have hqNext : start + q + 1 < N := Nat.lt_of_le_of_lt
      (by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.succ_le_of_lt hqt) start) hScan.end_bound
    have h := hScan.rows q hq hqt
    dsimp only at h
    rw [current q hq hqt.le, flipped q hq hqt.le hqNext] at h
    exact h
  have hInitial : ∀ q, cost first (g start) (g (start + 1)) q ≤
      cost first (g (start + 1)) (g (start + 1)) q := by
    have hCurrent := rank_certification_measure_of_choice hTables g first
    have hPrevious := rank_certification_measure_after_previous_choice_toggle hTables g
      ⟨start, Nat.lt_of_le_of_lt (Nat.le_succ start) hstart⟩ first rfl
    rw [← hScan.mask_eq] at hCurrent hPrevious
    have h := hScan.initial.1
    rw [hCurrent, hPrevious] at h
    change cost first (g (start + 1 - 1)) (g (start + 1)) (g (start + 1 + 1)) ≤
      cost first (!(g (start + 1 - 1))) (g (start + 1)) (g (start + 1 + 1)) at h
    rw [Nat.add_sub_cancel] at h
    intro q
    by_cases hSame : g (start + 1) = g start
    · rw [hSame]
    · have hOther : g (start + 1) = !(g start) := Bool.eq_not_of_ne hSame
      have hColumn := periodic_rectangle_minimum_at_all_columns
        (fun l z => cost first l (g (start + 1)) z)
        (hTables.rectangle first (g (start + 1))) (g start) (g (start + 1 + 1)) h q
      rw [← hOther] at hColumn
      exact hColumn
  have hCurrentLow := hLow
  have hFlippedLow := (hScan.terminal hNext).mp hLow
  rw [current t hScan.end_pos le_rfl] at hCurrentLow
  rw [flipped t hScan.end_pos le_rfl hNext] at hFlippedLow
  have hAfter : g (start + t + 1) = false :=
    hScan.after (start + t + 1) (Nat.lt_succ_self (start + t))
  rw [hAfter, Nat.add_sub_assoc hScan.end_pos] at hCurrentLow hFlippedLow
  change cost first (g (start + (t - 1))) (g (start + t)) false ≤
    low + (if sequence t then 31 else 0) at hCurrentLow
  change cost first (g (start + (t - 1))) (g (start + t)) true ≤
    low + (if sequence t then 31 else 0) at hFlippedLow
  have hTerminal (q : Bool) : cost first (g (start + (t - 1))) (g (start + t)) q ≤
      low + (if sequence t then 31 else 0) := by
    cases q with
    | false => exact hCurrentLow
    | true => exact hFlippedLow
  apply periodic_first_high_terminal_low_scan_length_le_two
    (cost first) low high t (fun q => g (start + q))
    (fun q => low + if sequence q then 31 else 0)
  · intro l o q l' o' q' hi hj
    exact high_integral_rows_own_eq_of_matching_tables hTables hn first first l o q l' o' q'
      (fun _ _ _ => rfl) hi hj
  · intro q _hq _hqt
    cases sequence q with
    | false =>
      change low ≤ low + 0 ∧ low + 0 ≤ low + 31
      rw [add_zero]
      exact ⟨le_rfl, le_add_of_nonneg_right (Nat.cast_nonneg 31)⟩
    | true => exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg 31), le_rfl⟩
  · rw [hFirstHigh]
    rfl
  · exact hInitial
  · intro q hq hqt
    simpa only [Nat.add_sub_assoc hq, Nat.add_assoc] using row q hq hqt
  · exact hTerminal

/-- Six consecutive actual originals on the same periodic phase supply all
four homogeneous successor tables, including the terminal row. No assertion
about an arbitrary eligible sentinel is used. -/
theorem rank_four_successor_tables_of_six_period_one_originals
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    {sideCores : Fin J → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (w : Fin 6 → Fin J) (start : ℕ) (hValues : ∀ q, (w q).val = start + q.val)
    (b : FreeGroup (Fin m)) (U : List (Fin m × Bool))
    (hRoot : ∀ q, familyRoots ∅ (w q) = b)
    (hBody : ∀ q, (familyOcc ∅ (w q)).2.1 = U)
    (hLeft : ∀ q, P.length < (familyOcc ∅ (w q)).1.length)
    (hRight : ∀ q, (familyOcc ∅ (w q)).1.length + U.length < P.length + N * a.toWord.length)
    (hShift : ∀ q : Fin 5, (familyOcc ∅ (w q.succ)).1.length =
      (familyOcc ∅ (w q.castSucc)).1.length + a.toWord.length) :
    ∀ i : Fin J, start + 1 ≤ i.val → i.val ≤ start + 4 →
      ∀ l o z, cost i l o z = cost (w 1) l o z := by
  have hCover (q : Fin 5) : w q.castSucc ⋖ w q.succ := by
    apply Fin.covBy_iff.mpr
    apply Nat.covBy_iff_add_one_eq.mpr
    rw [hValues, hValues]
    exact Nat.add_assoc start q.val 1
  have hKRight (q : Fin 6) : (familyOcc ∅ (w q)).1.length ≤ P.length + N * a.toWord.length :=
    (Nat.le_add_right _ U.length).trans (hRight q).le
  have pair (q : Fin 3) : ∀ l o z,
      cost (w q.succ.castSucc.castSucc) l o z = cost (w q.succ.succ.castSucc) l o z := by
    exact rank_certification_eight_corners_of_physical_translates hm hn hbound hr hprev
      hFamily hNarrow hSigned hTables a P Q N hword
      (fun side => if side then w q.succ.castSucc.castSucc else w q.castSucc.castSucc.castSucc)
      (fun side => if side then w q.succ.succ.castSucc else w q.succ.castSucc.castSucc)
      (fun side => if side then w q.succ.succ.succ else w q.succ.succ.castSucc)
      (fun side => by
        cases side with
        | false => exact hCover q.castSucc.castSucc
        | true => exact hCover q.succ.castSucc)
      (fun side => by
        cases side with
        | false => exact hCover q.succ.castSucc
        | true => exact hCover q.succ.succ)
      b b b U U
      (fun side => by
        cases side with
        | false => exact hRoot q.castSucc.castSucc.castSucc
        | true => exact hRoot q.succ.castSucc.castSucc)
      (fun side => by
        cases side with
        | false => exact hRoot q.succ.castSucc.castSucc
        | true => exact hRoot q.succ.succ.castSucc)
      (fun side => by
        cases side with
        | false => exact hRoot q.succ.succ.castSucc
        | true => exact hRoot q.succ.succ.succ)
      (fun side => by
        cases side with
        | false => exact hBody q.castSucc.castSucc.castSucc
        | true => exact hBody q.succ.castSucc.castSucc)
      (fun side => by
        cases side with
        | false => exact hBody q.succ.castSucc.castSucc
        | true => exact hBody q.succ.succ.castSucc)
      (fun side => by
        cases side with
        | false => exact hLeft q.castSucc.castSucc.castSucc
        | true => exact hLeft q.succ.castSucc.castSucc)
      (fun side => by
        cases side with
        | false => exact hRight q.succ.castSucc.castSucc
        | true => exact hRight q.succ.succ.castSucc)
      (fun side => by
        cases side with
        | false => exact hKRight q.succ.succ.castSucc
        | true => exact hKRight q.succ.succ.succ)
      (hShift q.castSucc.castSucc) (hShift q.succ.castSucc) (hShift q.succ.succ)
  have hFour := periodic_four_rows_of_adjacent_matches (fun q => cost (w q)) pair
  exact periodic_four_row_table_at_consecutive_labels w hValues cost hFour

private theorem periodic_adjacent_anchor_arithmetic (base period : ℕ) :
    base + 5 * period + period = base + 6 * period ∧
      base + 7 * period = base + 6 * period + period ∧
      base + 11 * period = base + 6 * period + 5 * period := by omega

private theorem periodic_adjacent_anchor_order {K : ℕ} (key : Fin K → ℕ)
    (hKey : StrictMono key) (previous center next : Fin K) (period : ℕ) (hPeriod : 0 < period)
    (hPrevious : key previous + period = key center)
    (hNext : key next = key center + period) : previous < center ∧ center < next := by
  exact ⟨hKey.lt_iff_lt.mp (by omega), hKey.lt_iff_lt.mp (by omega)⟩

theorem interior_periodic_window_copy_bounds
    (period N q phase body : ℕ) (hPeriod : 0 < period) (hN : 15 ≤ N)
    (hPhase : 0 < phase) (hPhaseLe : phase ≤ period) (hBody : body < 2 * period)
    (hLeft : 6 * period < q * period + phase)
    (hRight : q * period + phase + body < (N - 6) * period) :
    6 ≤ q ∧ 13 ≤ min 15 (N - q + 6) ∧
      (q - 6) + min 15 (N - q + 6) ≤ N ∧ min 15 (N - q + 6) ≤ 15 ∧
      12 * period + phase + body < min 15 (N - q + 6) * period := by
  have hq : 6 ≤ q := by
    by_contra hsmall
    have hmul := Nat.mul_le_mul_right period (show q ≤ 5 by omega)
    omega
  have hqUpper : q < N - 6 := (Nat.mul_lt_mul_right hPeriod).mp (by omega)
  have hqN : q ≤ N := by omega
  have hD : 13 ≤ min 15 (N - q + 6) := by omega
  refine ⟨hq, hD, ?_, Nat.min_le_left _ _, ?_⟩
  · have hmin := Nat.min_le_right 15 (N - q + 6)
    omega
  · by_cases hLong : 15 ≤ N - q + 6
    · rw [Nat.min_eq_left hLong]
      omega
    · have hLess : N - q + 6 ≤ 15 := by omega
      rw [Nat.min_eq_right hLess]
      have hsum : (N - q + 6) + q = (N - 6) + 12 := by omega
      have hmul := congrArg (fun k => k * period) hsum
      simp only [Nat.add_mul] at hmul
      simp only [Nat.add_mul]
      omega

theorem six_rotated_copies_at_periodic_cut {α : Type*}
    (a P Q L R : List α) (N q : ℕ) (hSplit : a = P ++ Q) (hFit : q + 7 ≤ N) :
    L ++ (List.replicate N a).flatten ++ R =
      (L ++ (List.replicate q a).flatten ++ P) ++
        (List.replicate 6 (Q ++ P)).flatten ++
          (Q ++ (List.replicate (N - (q + 7)) a).flatten ++ R) := by
  have hMiddle : P ++ (List.replicate 6 (Q ++ P)).flatten ++ Q =
      (List.replicate 7 a).flatten := by
    rw [append_flatten_replicate_swap Q P 6]
    simp only [List.append_assoc, ← hSplit]
    conv_rhs => rw [show 7 = 6 + 1 by omega, List.replicate_succ', List.flatten_append,
      List.flatten_singleton]
  have hPower : (List.replicate N a).flatten =
      (List.replicate q a).flatten ++ (List.replicate 7 a).flatten ++
        (List.replicate (N - (q + 7)) a).flatten := by
    conv_lhs => rw [show N = (q + 7) + (N - (q + 7)) by omega]
    rw [List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append]
  rw [hPower, ← hMiddle]
  simp only [List.append_assoc]

theorem exists_six_rotated_copies_after_prefix {α : Type*}
    (a cutPrefix : List α) (D : ℕ) (ha : a ≠ []) (hD : 6 ≤ D)
    (hPrefix : cutPrefix <+: (List.replicate D a).flatten)
    (hRoom : cutPrefix.length + 6 * a.length < D * a.length) :
    ∃ P Q tail : List α, a = P ++ Q ∧
      (List.replicate D a).flatten = cutPrefix ++ (List.replicate 6 (Q ++ P)).flatten ++ tail := by
  have hapos : 0 < a.length := List.length_pos_iff.mpr ha
  obtain ⟨q, P, hP, _hPlen, hPrefixWord⟩ :=
    PowerRemainder.exists_of_prefix_power a cutPrefix ha D hPrefix
  obtain ⟨Q, hSplit⟩ := hP
  have hPrefixLength := congrArg List.length hPrefixWord
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hPrefixLength
  have hDLength : (D - 6) * a.length + 6 * a.length = D * a.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hD]
  have hq : q < D - 6 := (Nat.mul_lt_mul_right hapos).mp (by omega)
  refine ⟨P, Q, Q ++ (List.replicate (D - (q + 7)) a).flatten, hSplit.symm, ?_⟩
  simpa only [List.nil_append, List.append_nil, ← hPrefixWord, List.append_assoc] using
    six_rotated_copies_at_periodic_cut a P Q [] [] D q hSplit.symm (by omega)

/-- Complete actual comparison windows, including both stopped policies,
are independent of their two external contexts. The source and target runs
need only the preceding-rank canonicality already carried by their families. -/
private theorem periodic_reference_bounds (start period body : ℕ)
    (hbody : body < 2 * period) :
    start < start + period ∧ start + period + body < start + 6 * period ∧ body < 2 * period := by
  omega

private theorem periodic_far_bound (start period : ℕ) (hperiod : 0 < period) :
    start + 4 * period < start + 5 * period := by
  omega

private theorem exists_rank_periodic_source_phase
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a b L R : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (hA : A ∈ canonicalWords n (r - 1)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (newHead newTail : List (Fin m × Bool))
    (hBword : B.toWord = newHead ++ (List.replicate 15 a.toWord).flatten ++ newTail)
    (M u T : List (Fin m × Bool)) (Kpow : ℕ)
    (hMax : IsMaximalRankOccurrence n r A M u T)
    (hb : b ^ n ∈ relators n r)
    (hFraction : u <+: (List.replicate Kpow b.toWord).flatten)
    (hLong : 78 * b.toWord.length ≤ u.length)
    (hDeepLeft : L.toWord.length + 6 * a.toWord.length < M.length)
    (hDeepRight : M.length + u.length < L.toWord.length + (Npow - 6) * a.toWord.length) :
    ∃ q phase : ℕ,
      FreeGroup.IsCyclicallyReduced a.toWord ∧ u.length < 2 * a.toWord.length ∧
      0 < phase ∧ phase ≤ a.toWord.length ∧
      M.length = L.toWord.length + q * a.toWord.length + phase ∧ 6 ≤ q ∧
      13 ≤ min 15 (Npow - q + 6) ∧
      (q - 6) + min 15 (Npow - q + 6) ≤ Npow ∧ min 15 (Npow - q + 6) ≤ 15 ∧
      12 * a.toWord.length + phase + u.length < min 15 (Npow - q + 6) * a.toWord.length := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun hz => ha.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hNLength : (Npow - 6) * a.toWord.length + 6 * a.toWord.length = Npow * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 6 ≤ Npow)]
  have hLeft : L.toWord.length < M.length := by omega
  have hRight : M.length + u.length < L.toWord.length + Npow * a.toWord.length := by omega
  have hNotOld : a ^ n ∉ (⋃ i ≤ r - 1, relators n i) := by
    intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨hir, hai⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hai⟩⟩)
  have hPowerInfix : (List.replicate Npow a.toWord).flatten <:+: A.toWord :=
    ⟨L.toWord, R.toWord, hAword.symm⟩
  have haCan := isCyclicallyCanonical_of_power_occurrence a ha hNotOld
    ⟨A, hA, (flatten_replicate_prefix a.toWord hNpow).isInfix.trans hPowerInfix⟩
  have hacyc := haCan.cyclicallyReduced
  have hActualWord := ((isMaximalRankOccurrence_iff n r A _ _ _).mp hMax).2.1
  obtain ⟨P, Q, hSourceLeft, hSourceRight, hPower⟩ := exists_pieces_of_literal_interval_containment
    A.toWord M u T
    L.toWord (List.replicate Npow a.toWord).flatten R.toWord hActualWord hAword hLeft.le
    (by simpa only [PowerRemainder.length_flatten_replicate] using hRight.le)
  have hShort : u.length < a.toWord.length + b.toWord.length :=
    new_relator_overlap_lt_sum_of_periods m n hm hn hbound r (by omega) hprev a b ha hacyc hnot
      hb Npow Kpow u ⟨P, Q, hPower.symm⟩ hFraction.isInfix
  have hTwo : u.length < 2 * a.toWord.length := by omega
  have hP : P ≠ [] := by
    intro hz
    have hl := congrArg List.length hSourceLeft
    simp only [hz, List.append_nil] at hl
    omega
  have hQ : Q ≠ [] := by
    intro hz
    have hl := congrArg List.length hPower
    have hp := congrArg List.length hSourceLeft
    simp only [hz, List.append_nil, List.length_append, PowerRemainder.length_flatten_replicate]
        at hl hp
    omega
  have hMax' : IsMaximalRankOccurrence n r A (L.toWord ++ P) u (Q ++ R.toWord) := by
    simpa only [hSourceLeft, hSourceRight] using hMax
  obtain ⟨q, p, leftLetter, rightLetter, Q₀, localTail, hp, hplen, hPword, _hQword, _hFour,
      _hEndMax⟩ :=
    hMax'.in_periodic_interior m n hm hn hbound r hprev A B
      a.toWord L.toWord R.toWord newHead newTail P u Q Npow
      (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)) hPower hP hQ hTwo hBword
  let phase := p ++ [leftLetter]
  have hPhasePositive : 0 < phase.length := by
    simp only [phase, List.length_append, List.length_singleton]
    omega
  have hPhaseLe : phase.length ≤ a.toWord.length := by
    simp only [phase, List.length_append, List.length_singleton]
    omega
  have hSourceStart : M.length = L.toWord.length + q * a.toWord.length + phase.length := by
    simp only [hSourceLeft, hPword, phase, List.length_append, List.length_singleton,
        PowerRemainder.length_flatten_replicate]
    omega
  obtain ⟨hq, hDLower, hFit, hDUpper, hOuterFit⟩ := interior_periodic_window_copy_bounds
    a.toWord.length Npow q phase.length u.length hapos hNpow hPhasePositive hPhaseLe hTwo
    (by omega) (by omega)
  exact ⟨q, phase.length, hacyc, hTwo, hPhasePositive, hPhaseLe, hSourceStart,
    hq, hDLower, hFit, hDUpper, hOuterFit⟩

private theorem rank_policies_eq_of_two_actual_six_period_contexts (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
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
    (hData : RankWinnerComparisonDataHypotheses m n r N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hRun : RankWinnerComparisonDataHypotheses m n r M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners)
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M) (oldBase newBase : ℕ)
    (hF : ∀ i, (f i).val = oldBase + i.val) (hG : ∀ i, (g i).val = newBase + i.val)
    (j kRight kRightFar kLeft kLeftFar : Fin K)
    (hPrevious : 0 < j.val) (hNext : j.val + 1 < K)
    (hCosts : ∀ i : Fin K, 0 < i.val → i.val + 1 < K → ∀ l own q,
      otherCost (g i) l own q = cost (f i) l own q)
    (hEdges : ∀ i k : Fin K, interacts (f i) (f k) ↔ otherInteracts (g i) (g k))
    (aF aI : FreeGroup (Fin m))
    (hAFPrimitive : IsPrimitive aF) (hAFCyclic : FreeGroup.IsCyclicallyReduced aF.toWord)
    (hAFNot : aF ^ n ∉ (⋃ i ≤ r, relators n i))
    (hAIPrimitive : IsPrimitive aI) (hAICyclic : FreeGroup.IsCyclicallyReduced aI.toWord)
    (hAINot : aI ^ n ∉ (⋃ i ≤ r, relators n i))
    (tailOldF tailNewF tailOldI tailNewI : List (Fin m × Bool))
    (hOldForward : A.toWord = (familyOcc ∅ (f j)).1 ++ (List.replicate 6 aF.toWord).flatten ++
        tailOldF)
    (hNewForward : B.toWord = (otherFamilyOcc ∅ (g j)).1 ++ (List.replicate 6 aF.toWord).flatten
        ++ tailNewF)
    (hOldInverse : A⁻¹.toWord = FreeGroup.invRev (familyOcc ∅ (f j)).2.2 ++
      (List.replicate 6 aI.toWord).flatten ++ tailOldI)
    (hNewInverse : B⁻¹.toWord = FreeGroup.invRev (otherFamilyOcc ∅ (g j)).2.2 ++
      (List.replicate 6 aI.toWord).flatten ++ tailNewI)
    (hRightOld : (familyOcc ∅ (f j)).1.length < (familyOcc ∅ (f kRight)).1.length ∧
      (familyOcc ∅ (f kRight)).1.length + (familyOcc ∅ (f kRight)).2.1.length <
        (familyOcc ∅ (f j)).1.length + 6 * aF.toWord.length ∧
      (familyOcc ∅ (f kRight)).2.1.length < 2 * aF.toWord.length)
    (hRightNew : (otherFamilyOcc ∅ (g j)).1.length < (otherFamilyOcc ∅ (g kRight)).1.length ∧
      (otherFamilyOcc ∅ (g kRight)).1.length + (otherFamilyOcc ∅ (g kRight)).2.1.length <
        (otherFamilyOcc ∅ (g j)).1.length + 6 * aF.toWord.length ∧
      (otherFamilyOcc ∅ (g kRight)).2.1.length < 2 * aF.toWord.length)
    (hLeftOld : (familyOcc ∅ (f j)).2.2.length < (familyOcc ∅ (f kLeft)).2.2.length ∧
      (familyOcc ∅ (f kLeft)).2.2.length + (familyOcc ∅ (f kLeft)).2.1.length <
        (familyOcc ∅ (f j)).2.2.length + 6 * aI.toWord.length ∧
      (familyOcc ∅ (f kLeft)).2.1.length < 2 * aI.toWord.length)
    (hLeftNew : (otherFamilyOcc ∅ (g j)).2.2.length < (otherFamilyOcc ∅ (g kLeft)).2.2.length ∧
      (otherFamilyOcc ∅ (g kLeft)).2.2.length + (otherFamilyOcc ∅ (g kLeft)).2.1.length <
        (otherFamilyOcc ∅ (g j)).2.2.length + 6 * aI.toWord.length ∧
      (otherFamilyOcc ∅ (g kLeft)).2.1.length < 2 * aI.toWord.length)
    (hRightFarOld :
      (familyOcc ∅ (f j)).1.length + 4 * aF.toWord.length < (familyOcc ∅ (f kRightFar)).1.length ∨
      ((familyOcc ∅ (f j)).1.length + 4 * aF.toWord.length ≤ (familyOcc ∅ (f kRightFar)).1.length ∧
        kRightFar.val + 1 < K))
    (hRightFarNew :
      (otherFamilyOcc ∅ (g j)).1.length + 4 * aF.toWord.length < (otherFamilyOcc ∅
          (g kRightFar)).1.length ∨
      ((otherFamilyOcc ∅ (g j)).1.length + 4 * aF.toWord.length ≤ (otherFamilyOcc ∅
          (g kRightFar)).1.length ∧
        kRightFar.val + 1 < K))
    (hLeftFarOld :
      (familyOcc ∅ (f j)).2.2.length + 4 * aI.toWord.length < (familyOcc ∅
          (f kLeftFar)).2.2.length ∨
      ((familyOcc ∅ (f j)).2.2.length + 4 * aI.toWord.length ≤ (familyOcc ∅
          (f kLeftFar)).2.2.length ∧
        0 < kLeftFar.val))
    (hLeftFarNew :
      (otherFamilyOcc ∅ (g j)).2.2.length + 4 * aI.toWord.length < (otherFamilyOcc ∅
          (g kLeftFar)).2.2.length ∨
      ((otherFamilyOcc ∅ (g j)).2.2.length + 4 * aI.toWord.length ≤ (otherFamilyOcc ∅
          (g kLeftFar)).2.2.length ∧
        0 < kLeftFar.val)) :
    ∀ bit, (allowedLeft (f j) bit ↔ otherAllowedLeft (g j) bit) ∧
      (allowedRight (f j) bit ↔ otherAllowedRight (g j) bit) := by
  classical
  have hprevCore : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hStopOld (own : Bool) (ha' : (f j).val + 1 < N) (t : ℕ) (gChoice : ℕ → Bool)
      (mask : Finset (Fin N)) (V : FreeGroup (Fin m))
      (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
        (f j).val t ha' own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then
            31 else 0) gChoice mask V) :
      j.val + t + 1 < K := by
    obtain ⟨far, _hBody, _hRoot, _hLength, hFarStart, hStop⟩ :=
      exists_periodic_original_label_beyond_scan_stopping_cut hm hn hbound (by omega) hprevCore
        hData.family hData.original_upper hData.signed hData.tables hScan aF hAFPrimitive
            hAFCyclic hAFNot
        (familyOcc ∅ (f j)).1 tailOldF 6 le_rfl hOldForward (f kRight)
        hRightOld.1 hRightOld.2.1 hRightOld.2.2
        (by change (familyOcc ∅ (f j)).1.length ≤ _; exact le_rfl)
    apply periodic_scan_forward_index_room (base := oldBase) kRightFar.isLt
    cases hRightFarOld with
    | inl hStrict =>
      have hFar : far < f kRightFar := hData.family.ordered.lt_iff_lt.mp
        (lt_of_le_of_lt hFarStart hStrict)
      have hEnd : (f j).val + t < (f kRightFar).val := lt_of_le_of_lt hStop hFar
      rw [hF j, hF kRightFar] at hEnd
      exact Or.inl hEnd
    | inr hRoom =>
      have hFar : far ≤ f kRightFar := hData.family.ordered.le_iff_le.mp
        (hFarStart.trans hRoom.1)
      have hEnd : (f j).val + t ≤ (f kRightFar).val := hStop.trans hFar
      rw [hF j, hF kRightFar] at hEnd
      exact Or.inr ⟨hEnd, hRoom.2⟩
  have hStopNew (own : Bool) (ha' : (g j).val + 1 < M) (t : ℕ) (gChoice : ℕ → Bool)
      (mask : Finset (Fin M)) (V : FreeGroup (Fin m))
      (hScan : RankCertificationScanWordHypotheses m n r M otherLengths otherWords otherSignedOcc
          otherSignedRoots
        (g j).val t ha' own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then
            31 else 0) gChoice mask V) :
      j.val + t + 1 < K := by
    obtain ⟨far, _hBody, _hRoot, _hLength, hFarStart, hStop⟩ :=
      exists_periodic_original_label_beyond_scan_stopping_cut hm hn hbound (by omega) hprevCore
        hRun.family hRun.original_upper hRun.signed hRun.tables hScan aF hAFPrimitive hAFCyclic
            hAFNot
        (otherFamilyOcc ∅ (g j)).1 tailNewF 6 le_rfl hNewForward (g kRight)
        hRightNew.1 hRightNew.2.1 hRightNew.2.2
        (by change (otherFamilyOcc ∅ (g j)).1.length ≤ _; exact le_rfl)
    apply periodic_scan_forward_index_room (base := newBase) kRightFar.isLt
    cases hRightFarNew with
    | inl hStrict =>
      have hFar : far < g kRightFar := hRun.family.ordered.lt_iff_lt.mp
        (lt_of_le_of_lt hFarStart hStrict)
      have hEnd : (g j).val + t < (g kRightFar).val := lt_of_le_of_lt hStop hFar
      rw [hG j, hG kRightFar] at hEnd
      exact Or.inl hEnd
    | inr hRoom =>
      have hFar : far ≤ g kRightFar := hRun.family.ordered.le_iff_le.mp
        (hFarStart.trans hRoom.1)
      have hEnd : (g j).val + t ≤ (g kRightFar).val := hStop.trans hFar
      rw [hG j, hG kRightFar] at hEnd
      exact Or.inr ⟨hEnd, hRoom.2⟩
  have hAllowedRight (own : Bool) : allowedRight (f j) own ↔ otherAllowedRight (g j) own := by
    constructor
    · exact rank_right_allowed_of_matching_window_and_stopping_cut hRun.signed hData.tables
        hRun.tables
        rankCertificationSequence interacts otherInteracts allowedLeft allowedRight
            otherAllowedLeft otherAllowedRight
        hData.policy hRun.policy f g oldBase newBase hF hG hCosts hEdges j hNext own
        (fun ha' t gChoice mask V hScan _hLow => hStopOld own ha' t gChoice mask V hScan)
    · exact rank_right_allowed_of_matching_window_and_stopping_cut hData.signed hRun.tables
        hData.tables
        rankCertificationSequence otherInteracts interacts otherAllowedLeft otherAllowedRight
            allowedLeft allowedRight
        hRun.policy hData.policy g f newBase oldBase hG hF
        (fun i hi0 hiNext l side q => (hCosts i hi0 hiNext l side q).symm)
        (fun i k => (hEdges i k).symm) j hNext own
        (fun ha' t gChoice mask V hScan _hLow => hStopNew own ha' t gChoice mask V hScan)
  have hOldInvFamily := rank_certification_family_inv hm hn hbound (by omega) hprevCore hData.family
  have hNewInvFamily := rank_certification_family_inv hm hn hbound (by omega) hprevCore hRun.family
  have hOldInvSigned := rank_certification_signed_family_inv hm hn hbound (by omega) hprevCore
      hData.family hData.signed
  have hNewInvSigned := rank_certification_signed_family_inv hm hn hbound (by omega) hprevCore
      hRun.family hRun.signed
  have hOldInvTables := rank_certification_measure_tables_inv hData.tables
  have hNewInvTables := rank_certification_measure_tables_inv hRun.tables
  dsimp only at hOldInvFamily hNewInvFamily hOldInvSigned hNewInvSigned
  have hAllowedLeft (own : Bool) : allowedLeft (f j) own ↔ otherAllowedLeft (g j) own := by
    constructor
    · intro hAllowed
      refine rank_left_allowed_of_matching_window_and_stopping_cut hRun.signed hData.tables
          hRun.tables
        hm hn hbound (by omega) hprevCore hRun.family rankCertificationSequence
        interacts otherInteracts allowedLeft allowedRight otherAllowedLeft otherAllowedRight
        hData.policy hRun.policy f g oldBase newBase hF hG hCosts hEdges j hPrevious own ?_ hAllowed
      intro ha' t gChoice mask V hScan _hLow
      obtain ⟨far, _hBody, _hRoot, _hLength, hFarStart, hStop⟩ :=
        exists_periodic_original_label_beyond_scan_stopping_cut hm hn hbound (by omega) hprevCore
          hOldInvFamily (fun p => by
            simpa only [Finset.image_empty, FreeGroup.invRev_length] using hData.original_upper
                p.rev)
          hOldInvSigned hOldInvTables hScan aI hAIPrimitive hAICyclic hAINot
          (FreeGroup.invRev (familyOcc ∅ (f j)).2.2) tailOldI 6 le_rfl hOldInverse (f kLeft).rev
          (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using
              hLeftOld.1)
          (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using
              hLeftOld.2.1)
          (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using
              hLeftOld.2.2)
          (by
            have hIndex : (⟨(f j).rev.val, (f j).rev.isLt⟩ : Fin N).rev = f j := by
              apply Fin.ext
              change N - ((N - ((f j).val + 1)) + 1) = (f j).val
              have := (f j).isLt
              omega
            simpa only [Finset.image_empty, hIndex] using
              (le_refl (FreeGroup.invRev (familyOcc ∅ (f j)).2.2).length))
      change K - (j.val + 1) + t + 1 < K
      apply periodic_scan_reverse_index_room (base := oldBase) (N := N) j.isLt
        ((hF j) ▸ (f j).isLt) ((hF kLeftFar) ▸ (f kLeftFar).isLt)
      cases hLeftFarOld with
      | inl hStrict =>
        have hFar : far < (f kLeftFar).rev := hOldInvFamily.ordered.lt_iff_lt.mp (by
          simp only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] at hFarStart ⊢
          exact lt_of_le_of_lt hFarStart hStrict)
        have hEnd : (f j).rev.val + t < (f kLeftFar).rev.val := lt_of_le_of_lt hStop hFar
        change N - ((f j).val + 1) + t < N - ((f kLeftFar).val + 1) at hEnd
        rw [hF j, hF kLeftFar] at hEnd
        exact Or.inl hEnd
      | inr hRoom =>
        have hFar : far ≤ (f kLeftFar).rev := hOldInvFamily.ordered.le_iff_le.mp (by
          simp only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] at hFarStart ⊢
          exact hFarStart.trans hRoom.1)
        have hEnd : (f j).rev.val + t ≤ (f kLeftFar).rev.val := hStop.trans hFar
        change N - ((f j).val + 1) + t ≤ N - ((f kLeftFar).val + 1) at hEnd
        rw [hF j, hF kLeftFar] at hEnd
        exact Or.inr ⟨hEnd, hRoom.2⟩
    · intro hAllowed
      refine rank_left_allowed_of_matching_window_and_stopping_cut hData.signed hRun.tables
          hData.tables
        hm hn hbound (by omega) hprevCore hData.family rankCertificationSequence
        otherInteracts interacts otherAllowedLeft otherAllowedRight allowedLeft allowedRight
        hRun.policy hData.policy g f newBase oldBase hG hF
        (fun i hi0 hiNext l side q => (hCosts i hi0 hiNext l side q).symm)
        (fun i k => (hEdges i k).symm) j hPrevious own ?_ hAllowed
      intro ha' t gChoice mask V hScan _hLow
      obtain ⟨far, _hBody, _hRoot, _hLength, hFarStart, hStop⟩ :=
        exists_periodic_original_label_beyond_scan_stopping_cut hm hn hbound (by omega) hprevCore
          hNewInvFamily (fun p => by
            simpa only [Finset.image_empty, FreeGroup.invRev_length] using hRun.original_upper
                p.rev)
          hNewInvSigned hNewInvTables hScan aI hAIPrimitive hAICyclic hAINot
          (FreeGroup.invRev (otherFamilyOcc ∅ (g j)).2.2) tailNewI 6 le_rfl hNewInverse
              (g kLeft).rev
          (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using
              hLeftNew.1)
          (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using
              hLeftNew.2.1)
          (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using
              hLeftNew.2.2)
          (by
            have hIndex : (⟨(g j).rev.val, (g j).rev.isLt⟩ : Fin M).rev = g j := by
              apply Fin.ext
              change M - ((M - ((g j).val + 1)) + 1) = (g j).val
              have := (g j).isLt
              omega
            simpa only [Finset.image_empty, hIndex] using
              (le_refl (FreeGroup.invRev (otherFamilyOcc ∅ (g j)).2.2).length))
      change K - (j.val + 1) + t + 1 < K
      apply periodic_scan_reverse_index_room (base := newBase) (N := M) j.isLt
        ((hG j) ▸ (g j).isLt) ((hG kLeftFar) ▸ (g kLeftFar).isLt)
      cases hLeftFarNew with
      | inl hStrict =>
        have hFar : far < (g kLeftFar).rev := hNewInvFamily.ordered.lt_iff_lt.mp (by
          simp only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] at hFarStart ⊢
          exact lt_of_le_of_lt hFarStart hStrict)
        have hEnd : (g j).rev.val + t < (g kLeftFar).rev.val := lt_of_le_of_lt hStop hFar
        change M - ((g j).val + 1) + t < M - ((g kLeftFar).val + 1) at hEnd
        rw [hG j, hG kLeftFar] at hEnd
        exact Or.inl hEnd
      | inr hRoom =>
        have hFar : far ≤ (g kLeftFar).rev := hNewInvFamily.ordered.le_iff_le.mp (by
          simp only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] at hFarStart ⊢
          exact hFarStart.trans hRoom.1)
        have hEnd : (g j).rev.val + t ≤ (g kLeftFar).rev.val := hStop.trans hFar
        change M - ((g j).val + 1) + t ≤ M - ((g kLeftFar).val + 1) at hEnd
        rw [hG j, hG kLeftFar] at hEnd
        exact Or.inr ⟨hEnd, hRoom.2⟩
  exact fun bit => ⟨hAllowedLeft bit, hAllowedRight bit⟩

theorem exists_rank_data_matching_periodic_window_with_anchors (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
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
    (hData : RankWinnerComparisonDataHypotheses m n r N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hRun : RankWinnerComparisonDataHypotheses m n r M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners)
    (hA : A ∈ canonicalWords n (r - 1))
    (a L R : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (newHead newTail : List (Fin m × Bool))
    (hBword : B.toWord = newHead ++ (List.replicate 15 a.toWord).flatten ++ newTail)
    (j : Fin N)
    (hDeepLeft : L.toWord.length + 6 * a.toWord.length < (familyOcc ∅ j).1.length)
    (hDeepRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + (Npow - 6) * a.toWord.length) :
    ∃ (otherJ : Fin M) (q phase : ℕ),
      0 < phase ∧ phase ≤ a.toWord.length ∧
      (familyOcc ∅ j).1.length = L.toWord.length + q * a.toWord.length + phase ∧
      (otherFamilyOcc ∅ otherJ).1.length = newHead.length + 6 * a.toWord.length + phase ∧
      (otherFamilyOcc ∅ otherJ).2.1 = (familyOcc ∅ j).2.1 ∧
      otherFamilyRoots ∅ otherJ = familyRoots ∅ j ∧
      lengths j = otherLengths otherJ ∧
      (∀ (own : Bool) (p : Bool × Bool),
        (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin N =>
            (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1 =
        (otherSignedOcc (if own then insert otherJ (Finset.univ.filter (fun i : Fin M =>
          (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin M =>
            (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true))) otherJ).2.1) ∧
      (∀ bit, (allowedLeft j bit ↔ otherAllowedLeft otherJ bit) ∧
        (allowedRight j bit ↔ otherAllowedRight otherJ bit)) ∧
      ∃ (K oldBase newBase : ℕ) (f : Fin K → Fin N) (g : Fin K → Fin M) (jK : Fin K),
        (∀ i, (f i).val = oldBase + i.val) ∧ (∀ i, (g i).val = newBase + i.val) ∧
        StrictMono f ∧ StrictMono g ∧ f jK = j ∧ g jK = otherJ ∧ 0 < jK.val ∧ jK.val + 1 < K ∧
        ∃ previous next : Fin K,
          previous < jK ∧ jK < next ∧
          (familyOcc ∅ (f previous)).2.1 = (familyOcc ∅ j).2.1 ∧
          (familyOcc ∅ (f next)).2.1 = (familyOcc ∅ j).2.1 ∧
          familyRoots ∅ (f previous) = familyRoots ∅ j ∧
          familyRoots ∅ (f next) = familyRoots ∅ j ∧
          (familyOcc ∅ (f previous)).1.length + a.toWord.length = (familyOcc ∅ j).1.length ∧
          (familyOcc ∅ (f next)).1.length = (familyOcc ∅ j).1.length + a.toWord.length ∧
        ∃ (b c : FreeGroup (Fin m)) (H H' R R' : List (Fin m × Bool)),
          b = familyRoots ∅ j ∧ b ^ n ∈ relators n r ∧ c ^ n ∈ relators n r ∧
          ∀ T : Finset (Fin K), ∃ middle : List (Fin m × Bool),
            (words (T.image f)).toWord = H ++ (List.replicate 15 b.toWord).flatten ++
              middle ++ (List.replicate 15 c.toWord).flatten ++ R ∧
            (otherWords (T.image g)).toWord = H' ++ (List.replicate 15 b.toWord).flatten ++
              middle ++ (List.replicate 15 c.toWord).flatten ++ R' ∧
            (∀ i, ∃ P : List (Fin m × Bool),
              (signedOcc (T.image f) (f i)).1 = H ++ P ∧ (otherSignedOcc (T.image g) (g i)).1 =
                  H' ++ P ∧
              (signedOcc (T.image f) (f i)).2.1 = (otherSignedOcc (T.image g) (g i)).2.1 ∧
              signedRoots (T.image f) (f i) = otherSignedRoots (T.image g) (g i)) ∧
            (∀ i, H.length < (signedOcc (T.image f) (f i)).1.length ∧
              (signedOcc (T.image f) (f i)).1.length + (signedOcc (T.image f) (f i)).2.1.length <
                H.length + ((List.replicate 15 b.toWord).flatten ++ middle ++ (List.replicate 15
                    c.toWord).flatten).length) ∧
            (∀ i, H'.length < (otherSignedOcc (T.image g) (g i)).1.length ∧
              (otherSignedOcc (T.image g) (g i)).1.length + (otherSignedOcc (T.image g)
                  (g i)).2.1.length <
                H'.length + ((List.replicate 15 b.toWord).flatten ++ middle ++ (List.replicate 15
                    c.toWord).flatten).length) := by
  classical
  have hprevCore : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨hMax, hb, hPeriod, ⟨Kpow, hFraction⟩, hLong, _hMeasure⟩ := hData.original_mark j
  let b := familyRoots ∅ j
  let u := (familyOcc ∅ j).2.1
  have huLength : u.length = (familyOcc ∅ j).2.1.length := rfl
  obtain ⟨q, phase, hacyc, hTwo, hPhasePositive, hPhaseLe, hSourceStart,
    hq, hDLower, hFit, hDUpper, hOuterFit⟩ :=
    exists_rank_periodic_source_phase m n hm hn hbound r (by omega) hprevCore
      A B a b L R Npow hNpow hA ha hnot hAword newHead newTail hBword
      (familyOcc ∅ j).1 u (familyOcc ∅ j).2.2 Kpow hMax hb hFraction
      (by simpa only [b, u] using hLong) hDeepLeft hDeepRight
  have hNLength : (Npow - 6) * a.toWord.length + 6 * a.toWord.length = Npow * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 6 ≤ Npow)]
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hLeft : L.toWord.length < (familyOcc ∅ j).1.length := by omega
  have hRight : (familyOcc ∅ j).1.length + u.length < L.toWord.length + Npow * a.toWord.length := by
    have hCopies := Nat.mul_le_mul_right a.toWord.length (show Npow - 6 ≤ Npow by omega)
    omega
  let D := min 15 (Npow - q + 6)
  let W₀ := (List.replicate D a.toWord).flatten
  let H₀ := L.toWord ++ (List.replicate (q - 6) a.toWord).flatten
  let R₀ := (List.replicate (Npow - ((q - 6) + D)) a.toWord).flatten ++ R.toWord
  let R₁ := (List.replicate (15 - D) a.toWord).flatten ++ newTail
  have hAwindow : A.toWord = H₀ ++ W₀ ++ R₀ := by
    have hPowerSplit : (List.replicate Npow a.toWord).flatten =
        (List.replicate (q - 6) a.toWord).flatten ++ (List.replicate D a.toWord).flatten ++
          (List.replicate (Npow - ((q - 6) + D)) a.toWord).flatten := by
      conv_lhs => rw [show Npow = ((q - 6) + D) + (Npow - ((q - 6) + D)) by dsimp only [D]; omega]
      rw [List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append]
    rw [hAword, hPowerSplit]
    simp only [H₀, W₀, R₀, List.append_assoc]
  have hBwindow : B.toWord = newHead ++ W₀ ++ R₁ := by
    have hPowerSplit : (List.replicate 15 a.toWord).flatten =
        (List.replicate D a.toWord).flatten ++ (List.replicate (15 - D) a.toWord).flatten := by
      rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hDUpper]
    rw [hBword, hPowerSplit]
    simp only [W₀, R₁, List.append_assoc]
  have hHLength : H₀.length = L.toWord.length + (q - 6) * a.toWord.length := by
    simp only [H₀, List.length_append, PowerRemainder.length_flatten_replicate]
  have hqLength : q * a.toWord.length = (q - 6) * a.toWord.length + 6 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hq]
  let start₀ := H₀.length + phase
  have hCenterStart : (familyOcc ∅ j).1.length = start₀ + 6 * a.toWord.length := by
    dsimp only [start₀]
    omega
  have hAt (k : Fin 13) : ∃ i : Fin N,
      (familyOcc ∅ i).2.1 = u ∧ familyRoots ∅ i = b ∧ lengths i = lengths j ∧
      (familyOcc ∅ i).1.length = start₀ + k.val * a.toWord.length := by
    have hMul : ((q - 6) + k.val) * a.toWord.length ≤ (q + 6) * a.toWord.length :=
      Nat.mul_le_mul_right _ (by have := k.isLt; omega)
    have hPlus : (q + 6) * a.toWord.length = q * a.toWord.length + 6 * a.toWord.length := by rw
        [Nat.add_mul]
    have hPhase : ((familyOcc ∅ j).1.length - L.toWord.length) % a.toWord.length =
        (((q - 6) + k.val) * a.toWord.length + phase) % a.toWord.length := by
      have hSourceCut : (familyOcc ∅ j).1.length - L.toWord.length = q * a.toWord.length +
          phase := by omega
      rw [hSourceCut]
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod,
        Nat.zero_add, Nat.mod_mod]
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod,
        Nat.zero_add, Nat.mod_mod]
    obtain ⟨i, hBody, hRoot, hLength, hStart⟩ :=
      exists_certification_original_label_at_periodic_position hm hn hbound hprevCore hData.family
        a L.toWord R.toWord Npow hAword j hLeft hRight
        (((q - 6) + k.val) * a.toWord.length + phase) (by omega) (by omega) hPhase
    refine ⟨i, hBody, hRoot, hLength, ?_⟩
    rw [Nat.add_mul] at hStart
    dsimp only [start₀]
    omega
  obtain ⟨i₀, hBody₀, hRoot₀, _hLength₀, hStart₀⟩ := hAt ⟨0, by omega⟩
  obtain ⟨i₁, hBody₁, hRoot₁, _hLength₁, hStart₁⟩ := hAt ⟨1, by omega⟩
  obtain ⟨i₅, hBody₅, hRoot₅, _hLength₅, hStart₅⟩ := hAt ⟨5, by omega⟩
  obtain ⟨i₇, hBody₇, hRoot₇, _hLength₇, hStart₇⟩ := hAt ⟨7, by omega⟩
  obtain ⟨i₁₁, hBody₁₁, hRoot₁₁, _hLength₁₁, hStart₁₁⟩ := hAt ⟨11, by omega⟩
  obtain ⟨i₁₂, hBody₁₂, hRoot₁₂, _hLength₁₂, hStart₁₂⟩ := hAt ⟨12, by omega⟩
  change (familyOcc ∅ i₀).1.length = start₀ + 0 * a.toWord.length at hStart₀
  change (familyOcc ∅ i₁).1.length = start₀ + 1 * a.toWord.length at hStart₁
  change (familyOcc ∅ i₅).1.length = start₀ + 5 * a.toWord.length at hStart₅
  change (familyOcc ∅ i₇).1.length = start₀ + 7 * a.toWord.length at hStart₇
  change (familyOcc ∅ i₁₁).1.length = start₀ + 11 * a.toWord.length at hStart₁₁
  change (familyOcc ∅ i₁₂).1.length = start₀ + 12 * a.toWord.length at hStart₁₂
  have hOrder₀₁ : i₀ < i₁ := hData.family.ordered.lt_iff_lt.mp (by omega)
  have hOrder₁j : i₁ < j := hData.family.ordered.lt_iff_lt.mp (by omega)
  have hOrderj₁₁ : j < i₁₁ := hData.family.ordered.lt_iff_lt.mp (by omega)
  have hOrder₁₁₁₂ : i₁₁ < i₁₂ := hData.family.ordered.lt_iff_lt.mp (by omega)
  have hLeftMargin : i₀.val + 1 < j.val := by
    change i₀.val < i₁.val at hOrder₀₁
    change i₁.val < j.val at hOrder₁j
    omega
  have hRightMargin : j.val + 1 < i₁₂.val := by
    change j.val < i₁₁.val at hOrderj₁₁
    change i₁₁.val < i₁₂.val at hOrder₁₁₁₂
    omega
  have hOtherData := hRun
  obtain ⟨K, oldBase, newBase, f, g, jK, hF, hG, hOldBase, hOldEnd, hf, hg,
    hjF, hjPrevious, hjNext, hOriginal, bGuard, cGuard, H, H', T, T', hbGuardRoot, hbGuard,
        hcGuard, hCube⟩ :=
    exists_rank_actual_matched_window_cube hData hm hn hbound (by omega) hprevCore hOtherData
      W₀ H₀ R₀ newHead R₁ hAwindow hBwindow i₀ j i₁₂ hLeftMargin hRightMargin
      (by dsimp only [start₀] at hStart₀; omega)
      (by simp only [W₀, PowerRemainder.length_flatten_replicate]; rw [hBody₁₂]; dsimp only [D,
          start₀] at *; omega)
      (hBody₁₂.trans hBody₀.symm) (hRoot₁₂.trans hRoot₀.symm)
  have hInWindow (i : Fin N) (hiL : i₀ < i) (hiR : i < i₁₂) : ∃ k : Fin K, f k = i := by
    let k : Fin K := ⟨i.val - oldBase, by
      change i₀.val < i.val at hiL
      change i.val < i₁₂.val at hiR
      omega⟩
    refine ⟨k, Fin.ext ?_⟩
    rw [hF k]
    change oldBase + (i.val - oldBase) = i.val
    change i₀.val < i.val at hiL
    omega
  obtain ⟨k₁, hFi₁⟩ := hInWindow i₁ hOrder₀₁ (hData.family.ordered.lt_iff_lt.mp (by omega))
  obtain ⟨k₅, hFi₅⟩ := hInWindow i₅ (hData.family.ordered.lt_iff_lt.mp (by omega))
      (hData.family.ordered.lt_iff_lt.mp (by omega))
  obtain ⟨k₇, hFi₇⟩ := hInWindow i₇ (hData.family.ordered.lt_iff_lt.mp (by omega))
      (hData.family.ordered.lt_iff_lt.mp (by omega))
  obtain ⟨k₁₁, hFi₁₁⟩ := hInWindow i₁₁ (hData.family.ordered.lt_iff_lt.mp (by omega)) hOrder₁₁₁₂
  have hCuts (i : Fin N) (k : Fin K) (hfi : f k = i) (hBody : (familyOcc ∅ i).2.1 = u) :
      ∃ P Q : List (Fin m × Bool), W₀ = P ++ u ++ Q ∧
        (familyOcc ∅ i).1 = H₀ ++ P ∧ (familyOcc ∅ i).2.2 = Q ++ R₀ ∧
        otherFamilyOcc ∅ (g k) = (newHead ++ P, u, Q ++ R₁) := by
    obtain ⟨P, Q, hW, hL, hR, hOcc, _hRoot⟩ := hOriginal k
    rw [hfi] at hW hL hR hOcc
    rw [hBody] at hW hOcc
    exact ⟨P, Q, hW, hL, hR, hOcc⟩
  obtain ⟨Pc, Qc, hWc, hLc, hRc, hOtherC⟩ := hCuts j jK hjF rfl
  obtain ⟨P₁, Q₁, hW₁, hL₁, hR₁, hOther₁⟩ := hCuts i₁ k₁ hFi₁ hBody₁
  obtain ⟨P₅, Q₅, hW₅, hL₅, hR₅, hOther₅⟩ := hCuts i₅ k₅ hFi₅ hBody₅
  obtain ⟨P₇, Q₇, hW₇, hL₇, hR₇, hOther₇⟩ := hCuts i₇ k₇ hFi₇ hBody₇
  obtain ⟨P₁₁, Q₁₁, hW₁₁, hL₁₁, hR₁₁, hOther₁₁⟩ := hCuts i₁₁ k₁₁ hFi₁₁ hBody₁₁
  have hPcLength : Pc.length = 6 * a.toWord.length + phase := by
    have h := congrArg List.length hLc
    simp only [List.length_append] at h
    dsimp only [start₀] at hCenterStart
    omega
  have hP₇Length : P₇.length = Pc.length + a.toWord.length := by
    have h := congrArg List.length hL₇
    simp only [List.length_append] at h
    dsimp only [start₀] at hStart₇
    omega
  have hP₁₁Length : P₁₁.length = Pc.length + 5 * a.toWord.length := by
    have h := congrArg List.length hL₁₁
    simp only [List.length_append] at h
    dsimp only [start₀] at hStart₁₁
    omega
  have hQ₅Length : Q₅.length = Qc.length + a.toWord.length := by
    have h := congrArg List.length hL₅
    have hc := congrArg List.length hWc
    have h₅ := congrArg List.length hW₅
    simp only [List.length_append] at h hc h₅
    dsimp only [start₀] at hStart₅
    omega
  have hQ₁Length : Q₁.length = Qc.length + 5 * a.toWord.length := by
    have h := congrArg List.length hL₁
    have hc := congrArg List.length hWc
    have h₁ := congrArg List.length hW₁
    simp only [List.length_append] at h hc h₁
    dsimp only [start₀] at hStart₁
    omega
  exact matching_window_of_anchor_room hprevCore huLength q phase hacyc hTwo hPhasePositive
    hPhaseLe hSourceStart hDLower hDUpper hOuterFit hapos hAwindow hBwindow hCenterStart i₀
    hRoot₀ i₁ i₅ hBody₅ hRoot₅ i₇ hBody₇ hRoot₇ i₁₁ i₁₂ hStart₀ hStart₁ hStart₅ hStart₇
    hStart₁₁ K oldBase newBase f g jK hF hG hf hg hjF hjPrevious hjNext hOriginal bGuard
    cGuard H H' T T' hbGuardRoot hbGuard hcGuard hCube k₁ hFi₁ k₅ hFi₅ k₇ hFi₇ k₁₁ hFi₁₁ Pc Qc
    hWc hLc hRc hOtherC P₁ Q₁ hR₁ hOther₁ P₅ Q₅ hR₅ hOther₅ P₇ Q₇ hOther₇ P₁₁ Q₁₁ hOther₁₁
    hPcLength hP₇Length hP₁₁Length hQ₅Length hQ₁Length
where
  matching_window_of_allowed_rows :
      let b : FreeGroup (Fin m) := familyRoots ∅ j
      let u : List (Fin m × Bool) := (familyOcc ∅ j).2.1
      ∀ (q : ℕ),
      ∀ (phase : ℕ),
      ∀ (_ : u.length < 2 * a.toWord.length),
      ∀ (_ : 0 < phase),
      ∀ (_ : phase ≤ a.toWord.length),
      ∀ (_ : (familyOcc ∅ j).1.length = L.toWord.length + q * a.toWord.length + phase),
      ∀ (_ : 0 < a.toWord.length),
      let D : ℕ := min 15 (Npow - q + 6)
      let W₀ : List (Fin m × Bool) := (List.replicate D a.toWord).flatten
      let H₀ : List (Fin m × Bool) := L.toWord ++ (List.replicate (q - 6) a.toWord).flatten
      let R₀ : List (Fin m × Bool) := (List.replicate (Npow - (q - 6 + D)) a.toWord).flatten ++
        R.toWord
      let R₁ : List (Fin m × Bool) := (List.replicate (15 - D) a.toWord).flatten ++ newTail
      let start₀ : ℕ := H₀.length + phase
      ∀ (i₀ : Fin N),
      ∀ (_ : familyRoots ∅ i₀ = b),
      ∀ (i₁ : Fin N),
      ∀ (i₅ : Fin N),
      ∀ (_ : (familyOcc ∅ i₅).2.1 = u),
      ∀ (_ : familyRoots ∅ i₅ = b),
      ∀ (i₇ : Fin N),
      ∀ (_ : (familyOcc ∅ i₇).2.1 = u),
      ∀ (_ : familyRoots ∅ i₇ = b),
      ∀ (i₁₁ : Fin N),
      ∀ (_ : Fin N),
      ∀ (_ : (familyOcc ∅ i₀).1.length = start₀ + 0 * a.toWord.length),
      ∀ (_ : (familyOcc ∅ i₁).1.length = start₀ + 1 * a.toWord.length),
      ∀ (K : ℕ),
      ∀ (oldBase : ℕ),
      ∀ (newBase : ℕ),
      ∀ (f : Fin K → Fin N),
      ∀ (g : Fin K → Fin M),
      ∀ (jK : Fin K),
      ∀ (_ : ∀ (i : Fin K), (↑(f i) : ℕ) = oldBase + (↑i : ℕ)),
      ∀ (_ : ∀ (i : Fin K), (↑(g i) : ℕ) = newBase + (↑i : ℕ)),
      ∀ (_ : StrictMono f),
      ∀ (_ : StrictMono g),
      ∀ (_ : f jK = j),
      ∀ (_ : 0 < (↑jK : ℕ)),
      ∀ (_ : (↑jK : ℕ) + 1 < K),
      ∀ (_ : ∀ (i : Fin K),
        ∃ P Q,
          W₀ = P ++ (familyOcc ∅ (f i)).2.1 ++ Q ∧
            (familyOcc ∅ (f i)).1 = H₀ ++ P ∧
              (familyOcc ∅ (f i)).2.2 = Q ++ R₀ ∧
                otherFamilyOcc ∅ (g i) = (newHead ++ P, (familyOcc ∅ (f i)).2.1, Q ++ R₁) ∧
                  otherFamilyRoots ∅ (g i) = familyRoots ∅ (f i)),
      ∀ (bGuard : FreeGroup (Fin m)),
      ∀ (cGuard : FreeGroup (Fin m)),
      ∀ (H : List (Fin m × Bool)),
      ∀ (H' : List (Fin m × Bool)),
      ∀ (T : List (Fin m × Bool)),
      ∀ (T' : List (Fin m × Bool)),
      ∀ (_ : bGuard = familyRoots ∅ i₀),
      ∀ (_ : bGuard ^ n ∈ relators n r),
      ∀ (_ : cGuard ^ n ∈ relators n r),
      ∀ (_ : ∀ (T_1 : Finset (Fin K)),
        ∃ middle,
          (words (Finset.image f T_1)).toWord =
              H ++ (List.replicate 15 bGuard.toWord).flatten ++ middle ++ (List.replicate 15
        cGuard.toWord).flatten ++ T ∧
            (otherWords (Finset.image g T_1)).toWord =
                H' ++ (List.replicate 15 bGuard.toWord).flatten ++ middle ++ (List.replicate 15
        cGuard.toWord).flatten ++ T' ∧
              (∀ (i : Fin K),
                  ∃ P,
                    (signedOcc (Finset.image f T_1) (f i)).1 = H ++ P ∧
                      (otherSignedOcc (Finset.image g T_1) (g i)).1 = H' ++ P ∧
                        (signedOcc (Finset.image f T_1) (f i)).2.1 = (otherSignedOcc
        (Finset.image g T_1) (g i)).2.1 ∧
                          signedRoots (Finset.image f T_1) (f i) = otherSignedRoots
        (Finset.image g T_1) (g i)) ∧
                (∀ (i : Fin K),
                    H.length < (signedOcc (Finset.image f T_1) (f i)).1.length ∧
                      (signedOcc (Finset.image f T_1) (f i)).1.length + (signedOcc (Finset.image
        f T_1) (f i)).2.1.length <
                        H.length +
                          ((List.replicate 15 bGuard.toWord).flatten ++ middle ++
                              (List.replicate 15 cGuard.toWord).flatten).length) ∧
                  ∀ (i : Fin K),
                    H'.length < (otherSignedOcc (Finset.image g T_1) (g i)).1.length ∧
                      (otherSignedOcc (Finset.image g T_1) (g i)).1.length +
                          (otherSignedOcc (Finset.image g T_1) (g i)).2.1.length <
                        H'.length +
                          ((List.replicate 15 bGuard.toWord).flatten ++ middle ++
                              (List.replicate 15 cGuard.toWord).flatten).length),
      ∀ (k₁ : Fin K),
      ∀ (_ : f k₁ = i₁),
      ∀ (k₅ : Fin K),
      ∀ (_ : f k₅ = i₅),
      ∀ (k₇ : Fin K),
      ∀ (_ : f k₇ = i₇),
      ∀ (k₁₁ : Fin K),
      ∀ (_ : f k₁₁ = i₁₁),
      ∀ (Pc : List (Fin m × Bool)),
      ∀ (Qc : List (Fin m × Bool)),
      ∀ (_ : otherFamilyOcc ∅ (g jK) = (newHead ++ Pc, u, Qc ++ R₁)),
      ∀ (_ : List (Fin m × Bool)),
      ∀ (_ : List (Fin m × Bool)),
      ∀ (_ : List (Fin m × Bool)),
      ∀ (_ : List (Fin m × Bool)),
      ∀ (_ : Pc.length = 6 * a.toWord.length + phase),
      ∀ (pf : List (Fin m × Bool)),
      ∀ (tailF : List (Fin m × Bool)),
      let aF : FreeGroup (Fin m) := FreeGroup.mk (a.toWord.rotate pf.length)
      ∀ (_ : aF.toWord.length = a.toWord.length),
      ∀ (_ : IsPrimitive aF),
      ∀ (_ : FreeGroup.IsCyclicallyReduced aF.toWord),
      ∀ (_ : FreeGroup.mk (a.toWord.rotate pf.length) ^ n ∉ ⋃ i, ⋃ (_ : i ≤ r), relators n i),
      ∀ (_ : A.toWord = (familyOcc ∅ j).1 ++ (List.replicate 6 aF.toWord).flatten ++ (tailF ++
        R₀)),
      ∀ (_ : B.toWord = (otherFamilyOcc ∅ (g jK)).1 ++ (List.replicate 6 aF.toWord).flatten ++
        (tailF ++ R₁)),
      ∀ (pi : List (Fin m × Bool)),
      ∀ (tailI : List (Fin m × Bool)),
      let aI : FreeGroup (Fin m) := FreeGroup.mk (a⁻¹.toWord.rotate pi.length)
      ∀ (_ : aI.toWord.length = a.toWord.length),
      ∀ (_ : IsPrimitive aI),
      ∀ (_ : FreeGroup.IsCyclicallyReduced aI.toWord),
      ∀ (_ : FreeGroup.mk (a⁻¹.toWord.rotate pi.length) ^ n ∉ ⋃ i, ⋃ (_ : i ≤ r), relators n i),
      ∀ (_ : A⁻¹.toWord =
        FreeGroup.invRev (familyOcc ∅ j).2.2 ++ (List.replicate 6 aI.toWord).flatten ++ (tailI
        ++ FreeGroup.invRev H₀)),
      ∀ (_ : B⁻¹.toWord =
        FreeGroup.invRev (otherFamilyOcc ∅ (g jK)).2.2 ++ (List.replicate 6 aI.toWord).flatten
        ++
          (tailI ++ FreeGroup.invRev newHead)),
      ∀ (_ : ∀ (i : Fin K),
        0 < (↑i : ℕ) →
          (↑i : ℕ) + 1 < K →
            lengths (f i) = otherLengths (g i) ∧
              ∀ (own : Bool) (p : Bool × Bool),
                (signedOcc
                          (if own = true then insert (f i) (Finset.univ.filter (fun i₁ : Fin N =>
                          (i₁ ⋖ f i ∧ p.1 = true) ∨ (f i ⋖ i₁ ∧ p.2 = true)))
                          else (Finset.univ.filter (fun i₁ : Fin N =>
                          (i₁ ⋖ f i ∧ p.1 = true) ∨ (f i ⋖ i₁ ∧ p.2 = true))))
                          (f i)).2.1 =
                    (otherSignedOcc
                          (if own = true then insert (g i) (Finset.univ.filter (fun i₁ : Fin M =>
                          (i₁ ⋖ g i ∧ p.1 = true) ∨ (g i ⋖ i₁ ∧ p.2 = true)))
                          else (Finset.univ.filter (fun i₁ : Fin M =>
                          (i₁ ⋖ g i ∧ p.1 = true) ∨ (g i ⋖ i₁ ∧ p.2 = true))))
                          (g i)).2.1 ∧
                  otherCost (g i) p.1 own p.2 = cost (f i) p.1 own p.2),
      ∀ (_ : ∀ (i : Fin K), 0 < (↑i : ℕ) → (↑i : ℕ) + 1 < K → ∀ (l own q : Bool), otherCost (g
        i) l own q = cost (f i) l own q),
      ∀ (_ : ∀ (i j : Fin K), interacts (f i) (f j) ↔ otherInteracts (g i) (g j)),
      ∀ (_ : (otherFamilyOcc ∅ (g k₇)).1.length = (otherFamilyOcc ∅ (g jK)).1.length +
        a.toWord.length),
      ∀ (_ : (otherFamilyOcc ∅ (g k₁₁)).1.length = (otherFamilyOcc ∅ (g jK)).1.length + 5 *
        a.toWord.length),
      ∀ (_ : (familyOcc ∅ i₇).1.length = (familyOcc ∅ j).1.length + a.toWord.length),
      ∀ (_ : (familyOcc ∅ i₅).1.length + a.toWord.length = (familyOcc ∅ j).1.length),
      ∀ (_ : k₅ < jK ∧ jK < k₇),
      ∀ (_ : (familyOcc ∅ i₁₁).1.length = (familyOcc ∅ j).1.length + 5 * a.toWord.length),
      ∀ (_ : (familyOcc ∅ i₅).2.2.length = (familyOcc ∅ j).2.2.length + a.toWord.length),
      ∀ (_ : (otherFamilyOcc ∅ (g k₅)).2.2.length = (otherFamilyOcc ∅ (g jK)).2.2.length +
        a.toWord.length),
      ∀ (_ : (familyOcc ∅ i₁).2.2.length = (familyOcc ∅ j).2.2.length + 5 * a.toWord.length),
      ∀ (_ : (otherFamilyOcc ∅ (g k₁)).2.2.length = (otherFamilyOcc ∅ (g jK)).2.2.length + 5 *
        a.toWord.length),
      ∀ (_ : (otherFamilyOcc ∅ (g k₇)).2.1 = u),
      ∀ (_ : (otherFamilyOcc ∅ (g k₅)).2.1 = u),
      ∃ (otherJ : Fin M) (q phase : ℕ),
        0 < phase ∧ phase ≤ a.toWord.length ∧
        (familyOcc ∅ j).1.length = L.toWord.length + q * a.toWord.length + phase ∧
        (otherFamilyOcc ∅ otherJ).1.length = newHead.length + 6 * a.toWord.length + phase ∧
        (otherFamilyOcc ∅ otherJ).2.1 = (familyOcc ∅ j).2.1 ∧
        otherFamilyRoots ∅ otherJ = familyRoots ∅ j ∧
        lengths j = otherLengths otherJ ∧
        (∀ (own : Bool) (p : Bool × Bool),
          (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
            (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
            else Finset.univ.filter (fun i : Fin N =>
              (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1 =
          (otherSignedOcc (if own then insert otherJ (Finset.univ.filter (fun i : Fin M =>
            (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true)))
            else Finset.univ.filter (fun i : Fin M =>
              (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true))) otherJ).2.1) ∧
        (∀ bit, (allowedLeft j bit ↔ otherAllowedLeft otherJ bit) ∧
          (allowedRight j bit ↔ otherAllowedRight otherJ bit)) ∧
        ∃ (K oldBase newBase : ℕ) (f : Fin K → Fin N) (g : Fin K → Fin M) (jK : Fin K),
          (∀ i, (f i).val = oldBase + i.val) ∧ (∀ i, (g i).val = newBase + i.val) ∧
          StrictMono f ∧ StrictMono g ∧ f jK = j ∧ g jK = otherJ ∧ 0 < jK.val ∧ jK.val + 1 < K ∧
          ∃ previous next : Fin K,
            previous < jK ∧ jK < next ∧
            (familyOcc ∅ (f previous)).2.1 = (familyOcc ∅ j).2.1 ∧
            (familyOcc ∅ (f next)).2.1 = (familyOcc ∅ j).2.1 ∧
            familyRoots ∅ (f previous) = familyRoots ∅ j ∧
            familyRoots ∅ (f next) = familyRoots ∅ j ∧
            (familyOcc ∅ (f previous)).1.length + a.toWord.length = (familyOcc ∅ j).1.length ∧
            (familyOcc ∅ (f next)).1.length = (familyOcc ∅ j).1.length + a.toWord.length ∧
          ∃ (b c : FreeGroup (Fin m)) (H H' R R' : List (Fin m × Bool)),
            b = familyRoots ∅ j ∧ b ^ n ∈ relators n r ∧ c ^ n ∈ relators n r ∧
            ∀ T : Finset (Fin K), ∃ middle : List (Fin m × Bool),
              (words (T.image f)).toWord = H ++ (List.replicate 15 b.toWord).flatten ++
                middle ++ (List.replicate 15 c.toWord).flatten ++ R ∧
              (otherWords (T.image g)).toWord = H' ++ (List.replicate 15 b.toWord).flatten ++
                middle ++ (List.replicate 15 c.toWord).flatten ++ R' ∧
              (∀ i, ∃ P : List (Fin m × Bool),
                (signedOcc (T.image f) (f i)).1 = H ++ P ∧ (otherSignedOcc (T.image g) (g i)).1 =
                    H' ++ P ∧
                (signedOcc (T.image f) (f i)).2.1 = (otherSignedOcc (T.image g) (g i)).2.1 ∧
                signedRoots (T.image f) (f i) = otherSignedRoots (T.image g) (g i)) ∧
              (∀ i, H.length < (signedOcc (T.image f) (f i)).1.length ∧
                (signedOcc (T.image f) (f i)).1.length + (signedOcc (T.image f) (f i)).2.1.length <
                  H.length + ((List.replicate 15 b.toWord).flatten ++ middle ++ (List.replicate 15
                      c.toWord).flatten).length) ∧
              (∀ i, H'.length < (otherSignedOcc (T.image g) (g i)).1.length ∧
                (otherSignedOcc (T.image g) (g i)).1.length + (otherSignedOcc (T.image g)
                    (g i)).2.1.length <
                  H'.length + ((List.replicate 15 b.toWord).flatten ++ middle ++ (List.replicate 15
                      c.toWord).flatten).length) := by
    classical
    intro b u q phase hTwo hPhasePositive hPhaseLe hSourceStart hapos D W₀ H₀ R₀ R₁ start₀ i₀
      hRoot₀ i₁ i₅ hBody₅ hRoot₅ i₇ hBody₇ hRoot₇ i₁₁ i₁₂ hStart₀ hStart₁ K oldBase newBase f g
      jK hF hG hf hg hjF hjPrevious hjNext hOriginal bGuard cGuard H H' T T' hbGuardRoot hbGuard
      hcGuard hCube k₁ hFi₁ k₅ hFi₅ k₇ hFi₇ k₁₁ hFi₁₁ Pc Qc hOtherC Q₁ Q₅ P₇ P₁₁ hPcLength pf
      tailF aF hAFLength hAFPrimitive hAFCyclic hAFNot hOldForward hNewForward pi tailI aI
      hAILength hAIPrimitive hAICyclic hAINot hOldInverse hNewInverse hRows hCosts hEdges
      hNewRefF hNewFifthF hOldRefF hOldPreviousStart hAnchorOrder hOldFarF hOldRefI' hNewRefI'
      hOldFarI hNewFarI hNewBody₇ hNewBody₅
    have hAllowed := rank_policies_eq_of_two_actual_six_period_contexts
      m n hm hn hbound r hr triangles hprev A B N M
        lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
        signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
        allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
        otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
        otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
            otherSideCoreRoots
        otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners hData
            hRun
        f g oldBase newBase hF hG jK k₇ k₁₁ k₅ k₁ hjPrevious hjNext hCosts hEdges
        aF aI hAFPrimitive hAFCyclic hAFNot hAIPrimitive hAICyclic hAINot
        (tailF ++ R₀) (tailF ++ R₁) (tailI ++ FreeGroup.invRev H₀) (tailI ++ FreeGroup.invRev
            newHead)
        (by simpa only [hjF] using hOldForward) hNewForward
        (by simpa only [hjF] using hOldInverse) hNewInverse
        (by simpa only [hjF, hFi₇, hBody₇, hAFLength, hOldRefF] using
          periodic_reference_bounds (familyOcc ∅ j).1.length a.toWord.length u.length hTwo)
        (by simpa only [hNewRefF, hNewBody₇, hAFLength] using
          periodic_reference_bounds (otherFamilyOcc ∅ (g jK)).1.length a.toWord.length u.length
              hTwo)
        (by simpa only [hjF, hFi₅, hBody₅, hAILength, hOldRefI'] using
          periodic_reference_bounds (familyOcc ∅ j).2.2.length a.toWord.length u.length hTwo)
        (by simpa only [hNewRefI', hNewBody₅, hAILength] using
          periodic_reference_bounds (otherFamilyOcc ∅ (g jK)).2.2.length a.toWord.length u.length
              hTwo)
        (Or.inl (by simpa only [hjF, hFi₁₁, hAFLength, hOldFarF] using
          periodic_far_bound (familyOcc ∅ j).1.length a.toWord.length hapos))
        (Or.inl (by simpa only [hAFLength, hNewFifthF] using
          periodic_far_bound (otherFamilyOcc ∅ (g jK)).1.length a.toWord.length hapos))
        (Or.inl (by simpa only [hjF, hFi₁, hAILength, hOldFarI] using
          periodic_far_bound (familyOcc ∅ j).2.2.length a.toWord.length hapos))
        (Or.inl (by simpa only [hAILength, hNewFarI] using
          periodic_far_bound (otherFamilyOcc ∅ (g jK)).2.2.length a.toWord.length hapos))
    have hTargetStart : (otherFamilyOcc ∅ (g jK)).1.length =
        newHead.length + 6 * a.toWord.length + phase := by
      simp only [hOtherC, List.length_append]
      omega
    have hRootMatch := (hOriginal jK).choose_spec.choose_spec.2.2.2.2
    rw [hjF] at hRootMatch
    refine ⟨g jK, q, phase, hPhasePositive, hPhaseLe, hSourceStart,
      hTargetStart, ?_, hRootMatch, ?_, ?_, ?_, ?_⟩
    · exact congrArg (fun t => t.2.1) hOtherC
    · simpa only [hjF] using (hRows jK hjPrevious hjNext).1
    · intro own p
      simpa only [hjF] using ((hRows jK hjPrevious hjNext).2 own p).1
    · intro bit
      simpa only [hjF] using hAllowed bit
    · refine ⟨K, oldBase, newBase, f, g, jK, hF, hG, hf, hg, hjF, rfl, hjPrevious, hjNext,
        k₅, k₇, hAnchorOrder.1, hAnchorOrder.2, ?_, ?_, ?_, ?_, ?_, ?_,
        bGuard, cGuard, H, H', T, T', hbGuardRoot.trans hRoot₀, hbGuard, hcGuard, hCube⟩
      · simpa only [hFi₅] using hBody₅
      · simpa only [hFi₇] using hBody₇
      · simpa only [hFi₅] using hRoot₅
      · simpa only [hFi₇] using hRoot₇
      · simpa only [hFi₅] using hOldPreviousStart
      · simpa only [hFi₇] using hOldRefF
  matching_window_of_anchor_room
      (hprevCore : ∀ i ≤ r - 1, RankCoreHypotheses m n i triangles) :
      let b : FreeGroup (Fin m) := familyRoots ∅ j
      let u : List (Fin m × Bool) := (familyOcc ∅ j).2.1
      ∀ (_ : u.length = (familyOcc ∅ j).2.1.length),
      ∀ (q : ℕ),
      ∀ (phase : ℕ),
      ∀ (_ : FreeGroup.IsCyclicallyReduced a.toWord),
      ∀ (_ : u.length < 2 * a.toWord.length),
      ∀ (_ : 0 < phase),
      ∀ (_ : phase ≤ a.toWord.length),
      ∀ (_ : (familyOcc ∅ j).1.length = L.toWord.length + q * a.toWord.length + phase),
      ∀ (_ : 13 ≤ min 15 (Npow - q + 6)),
      ∀ (_ : min 15 (Npow - q + 6) ≤ 15),
      ∀ (_ : 12 * a.toWord.length + phase + u.length < min 15 (Npow - q + 6) * a.toWord.length),
      ∀ (_ : 0 < a.toWord.length),
      let D : ℕ := min 15 (Npow - q + 6)
      let W₀ : List (Fin m × Bool) := (List.replicate D a.toWord).flatten
      let H₀ : List (Fin m × Bool) := L.toWord ++ (List.replicate (q - 6) a.toWord).flatten
      let R₀ : List (Fin m × Bool) := (List.replicate (Npow - (q - 6 + D)) a.toWord).flatten ++
        R.toWord
      let R₁ : List (Fin m × Bool) := (List.replicate (15 - D) a.toWord).flatten ++ newTail
      ∀ (_ : A.toWord = H₀ ++ W₀ ++ R₀),
      ∀ (_ : B.toWord = newHead ++ W₀ ++ R₁),
      let start₀ : ℕ := H₀.length + phase
      ∀ (_ : (familyOcc ∅ j).1.length = start₀ + 6 * a.toWord.length),
      ∀ (i₀ : Fin N),
      ∀ (_ : familyRoots ∅ i₀ = b),
      ∀ (i₁ : Fin N),
      ∀ (i₅ : Fin N),
      ∀ (_ : (familyOcc ∅ i₅).2.1 = u),
      ∀ (_ : familyRoots ∅ i₅ = b),
      ∀ (i₇ : Fin N),
      ∀ (_ : (familyOcc ∅ i₇).2.1 = u),
      ∀ (_ : familyRoots ∅ i₇ = b),
      ∀ (i₁₁ : Fin N),
      ∀ (_ : Fin N),
      ∀ (_ : (familyOcc ∅ i₀).1.length = start₀ + 0 * a.toWord.length),
      ∀ (_ : (familyOcc ∅ i₁).1.length = start₀ + 1 * a.toWord.length),
      ∀ (_ : (familyOcc ∅ i₅).1.length = start₀ + 5 * a.toWord.length),
      ∀ (_ : (familyOcc ∅ i₇).1.length = start₀ + 7 * a.toWord.length),
      ∀ (_ : (familyOcc ∅ i₁₁).1.length = start₀ + 11 * a.toWord.length),
      ∀ (K : ℕ),
      ∀ (oldBase : ℕ),
      ∀ (newBase : ℕ),
      ∀ (f : Fin K → Fin N),
      ∀ (g : Fin K → Fin M),
      ∀ (jK : Fin K),
      ∀ (_ : ∀ (i : Fin K), (↑(f i) : ℕ) = oldBase + (↑i : ℕ)),
      ∀ (_ : ∀ (i : Fin K), (↑(g i) : ℕ) = newBase + (↑i : ℕ)),
      ∀ (_ : StrictMono f),
      ∀ (_ : StrictMono g),
      ∀ (_ : f jK = j),
      ∀ (_ : 0 < (↑jK : ℕ)),
      ∀ (_ : (↑jK : ℕ) + 1 < K),
      ∀ (_ : ∀ (i : Fin K),
        ∃ P Q,
          W₀ = P ++ (familyOcc ∅ (f i)).2.1 ++ Q ∧
            (familyOcc ∅ (f i)).1 = H₀ ++ P ∧
              (familyOcc ∅ (f i)).2.2 = Q ++ R₀ ∧
                otherFamilyOcc ∅ (g i) = (newHead ++ P, (familyOcc ∅ (f i)).2.1, Q ++ R₁) ∧
                  otherFamilyRoots ∅ (g i) = familyRoots ∅ (f i)),
      ∀ (bGuard : FreeGroup (Fin m)),
      ∀ (cGuard : FreeGroup (Fin m)),
      ∀ (H : List (Fin m × Bool)),
      ∀ (H' : List (Fin m × Bool)),
      ∀ (T : List (Fin m × Bool)),
      ∀ (T' : List (Fin m × Bool)),
      ∀ (_ : bGuard = familyRoots ∅ i₀),
      ∀ (_ : bGuard ^ n ∈ relators n r),
      ∀ (_ : cGuard ^ n ∈ relators n r),
      ∀ (_ : ∀ (T_1 : Finset (Fin K)),
        ∃ middle,
          (words (Finset.image f T_1)).toWord =
              H ++ (List.replicate 15 bGuard.toWord).flatten ++ middle ++ (List.replicate 15
        cGuard.toWord).flatten ++ T ∧
            (otherWords (Finset.image g T_1)).toWord =
                H' ++ (List.replicate 15 bGuard.toWord).flatten ++ middle ++ (List.replicate 15
        cGuard.toWord).flatten ++ T' ∧
              (∀ (i : Fin K),
                  ∃ P,
                    (signedOcc (Finset.image f T_1) (f i)).1 = H ++ P ∧
                      (otherSignedOcc (Finset.image g T_1) (g i)).1 = H' ++ P ∧
                        (signedOcc (Finset.image f T_1) (f i)).2.1 = (otherSignedOcc
        (Finset.image g T_1) (g i)).2.1 ∧
                          signedRoots (Finset.image f T_1) (f i) = otherSignedRoots
        (Finset.image g T_1) (g i)) ∧
                (∀ (i : Fin K),
                    H.length < (signedOcc (Finset.image f T_1) (f i)).1.length ∧
                      (signedOcc (Finset.image f T_1) (f i)).1.length + (signedOcc (Finset.image
        f T_1) (f i)).2.1.length <
                        H.length +
                          ((List.replicate 15 bGuard.toWord).flatten ++ middle ++
                              (List.replicate 15 cGuard.toWord).flatten).length) ∧
                  ∀ (i : Fin K),
                    H'.length < (otherSignedOcc (Finset.image g T_1) (g i)).1.length ∧
                      (otherSignedOcc (Finset.image g T_1) (g i)).1.length +
                          (otherSignedOcc (Finset.image g T_1) (g i)).2.1.length <
                        H'.length +
                          ((List.replicate 15 bGuard.toWord).flatten ++ middle ++
                              (List.replicate 15 cGuard.toWord).flatten).length),
      ∀ (k₁ : Fin K),
      ∀ (_ : f k₁ = i₁),
      ∀ (k₅ : Fin K),
      ∀ (_ : f k₅ = i₅),
      ∀ (k₇ : Fin K),
      ∀ (_ : f k₇ = i₇),
      ∀ (k₁₁ : Fin K),
      ∀ (_ : f k₁₁ = i₁₁),
      ∀ (Pc : List (Fin m × Bool)),
      ∀ (Qc : List (Fin m × Bool)),
      ∀ (_ : W₀ = Pc ++ u ++ Qc),
      ∀ (_ : (familyOcc ∅ j).1 = H₀ ++ Pc),
      ∀ (_ : (familyOcc ∅ j).2.2 = Qc ++ R₀),
      ∀ (_ : otherFamilyOcc ∅ (g jK) = (newHead ++ Pc, u, Qc ++ R₁)),
      ∀ (P₁ : List (Fin m × Bool)),
      ∀ (Q₁ : List (Fin m × Bool)),
      ∀ (_ : (familyOcc ∅ i₁).2.2 = Q₁ ++ R₀),
      ∀ (_ : otherFamilyOcc ∅ (g k₁) = (newHead ++ P₁, u, Q₁ ++ R₁)),
      ∀ (P₅ : List (Fin m × Bool)),
      ∀ (Q₅ : List (Fin m × Bool)),
      ∀ (_ : (familyOcc ∅ i₅).2.2 = Q₅ ++ R₀),
      ∀ (_ : otherFamilyOcc ∅ (g k₅) = (newHead ++ P₅, u, Q₅ ++ R₁)),
      ∀ (P₇ : List (Fin m × Bool)),
      ∀ (Q₇ : List (Fin m × Bool)),
      ∀ (_ : otherFamilyOcc ∅ (g k₇) = (newHead ++ P₇, u, Q₇ ++ R₁)),
      ∀ (P₁₁ : List (Fin m × Bool)),
      ∀ (Q₁₁ : List (Fin m × Bool)),
      ∀ (_ : otherFamilyOcc ∅ (g k₁₁) = (newHead ++ P₁₁, u, Q₁₁ ++ R₁)),
      ∀ (_ : Pc.length = 6 * a.toWord.length + phase),
      ∀ (_ : P₇.length = Pc.length + a.toWord.length),
      ∀ (_ : P₁₁.length = Pc.length + 5 * a.toWord.length),
      ∀ (_ : Q₅.length = Qc.length + a.toWord.length),
      ∀ (_ : Q₁.length = Qc.length + 5 * a.toWord.length),
      ∃ (otherJ : Fin M) (q phase : ℕ),
        0 < phase ∧ phase ≤ a.toWord.length ∧
        (familyOcc ∅ j).1.length = L.toWord.length + q * a.toWord.length + phase ∧
        (otherFamilyOcc ∅ otherJ).1.length = newHead.length + 6 * a.toWord.length + phase ∧
        (otherFamilyOcc ∅ otherJ).2.1 = (familyOcc ∅ j).2.1 ∧
        otherFamilyRoots ∅ otherJ = familyRoots ∅ j ∧
        lengths j = otherLengths otherJ ∧
        (∀ (own : Bool) (p : Bool × Bool),
          (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
            (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
            else Finset.univ.filter (fun i : Fin N =>
              (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1 =
          (otherSignedOcc (if own then insert otherJ (Finset.univ.filter (fun i : Fin M =>
            (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true)))
            else Finset.univ.filter (fun i : Fin M =>
              (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true))) otherJ).2.1) ∧
        (∀ bit, (allowedLeft j bit ↔ otherAllowedLeft otherJ bit) ∧
          (allowedRight j bit ↔ otherAllowedRight otherJ bit)) ∧
        ∃ (K oldBase newBase : ℕ) (f : Fin K → Fin N) (g : Fin K → Fin M) (jK : Fin K),
          (∀ i, (f i).val = oldBase + i.val) ∧ (∀ i, (g i).val = newBase + i.val) ∧
          StrictMono f ∧ StrictMono g ∧ f jK = j ∧ g jK = otherJ ∧ 0 < jK.val ∧ jK.val + 1 < K ∧
          ∃ previous next : Fin K,
            previous < jK ∧ jK < next ∧
            (familyOcc ∅ (f previous)).2.1 = (familyOcc ∅ j).2.1 ∧
            (familyOcc ∅ (f next)).2.1 = (familyOcc ∅ j).2.1 ∧
            familyRoots ∅ (f previous) = familyRoots ∅ j ∧
            familyRoots ∅ (f next) = familyRoots ∅ j ∧
            (familyOcc ∅ (f previous)).1.length + a.toWord.length = (familyOcc ∅ j).1.length ∧
            (familyOcc ∅ (f next)).1.length = (familyOcc ∅ j).1.length + a.toWord.length ∧
          ∃ (b c : FreeGroup (Fin m)) (H H' R R' : List (Fin m × Bool)),
            b = familyRoots ∅ j ∧ b ^ n ∈ relators n r ∧ c ^ n ∈ relators n r ∧
            ∀ T : Finset (Fin K), ∃ middle : List (Fin m × Bool),
              (words (T.image f)).toWord = H ++ (List.replicate 15 b.toWord).flatten ++
                middle ++ (List.replicate 15 c.toWord).flatten ++ R ∧
              (otherWords (T.image g)).toWord = H' ++ (List.replicate 15 b.toWord).flatten ++
                middle ++ (List.replicate 15 c.toWord).flatten ++ R' ∧
              (∀ i, ∃ P : List (Fin m × Bool),
                (signedOcc (T.image f) (f i)).1 = H ++ P ∧ (otherSignedOcc (T.image g) (g i)).1 =
                    H' ++ P ∧
                (signedOcc (T.image f) (f i)).2.1 = (otherSignedOcc (T.image g) (g i)).2.1 ∧
                signedRoots (T.image f) (f i) = otherSignedRoots (T.image g) (g i)) ∧
              (∀ i, H.length < (signedOcc (T.image f) (f i)).1.length ∧
                (signedOcc (T.image f) (f i)).1.length + (signedOcc (T.image f) (f i)).2.1.length <
                  H.length + ((List.replicate 15 b.toWord).flatten ++ middle ++ (List.replicate 15
                      c.toWord).flatten).length) ∧
              (∀ i, H'.length < (otherSignedOcc (T.image g) (g i)).1.length ∧
                (otherSignedOcc (T.image g) (g i)).1.length + (otherSignedOcc (T.image g)
                    (g i)).2.1.length <
                  H'.length + ((List.replicate 15 b.toWord).flatten ++ middle ++ (List.replicate 15
                      c.toWord).flatten).length) := by
    classical
    intro b u huLength q phase hacyc hTwo hPhasePositive hPhaseLe hSourceStart hDLower hDUpper
      hOuterFit hapos D W₀ H₀ R₀ R₁ hAwindow hBwindow start₀ hCenterStart i₀ hRoot₀ i₁ i₅ hBody₅
      hRoot₅ i₇ hBody₇ hRoot₇ i₁₁ i₁₂ hStart₀ hStart₁ hStart₅ hStart₇ hStart₁₁ K oldBase newBase
      f g jK hF hG hf hg hjF hjPrevious hjNext hOriginal bGuard cGuard H H' T T' hbGuardRoot
      hbGuard hcGuard hCube k₁ hFi₁ k₅ hFi₅ k₇ hFi₇ k₁₁ hFi₁₁ Pc Qc hWc hLc hRc hOtherC P₁ Q₁
      hR₁ hOther₁ P₅ Q₅ hR₅ hOther₅ P₇ Q₇ hOther₇ P₁₁ Q₁₁ hOther₁₁ hPcLength hP₇Length
      hP₁₁Length hQ₅Length hQ₁Length
    have hRoom : Pc.length + 6 * a.toWord.length < D * a.toWord.length := by
      change 12 * a.toWord.length + phase + u.length < D * a.toWord.length at hOuterFit
      omega
    obtain ⟨pf, qf, tailF, hSplitF, hSixF⟩ := exists_six_rotated_copies_after_prefix a.toWord Pc D
      (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)) (by omega)
      ⟨u ++ Qc, by simpa only [W₀, List.append_assoc] using hWc.symm⟩ hRoom
    change W₀ = Pc ++ (List.replicate 6 (qf ++ pf)).flatten ++ tailF at hSixF
    let aF := FreeGroup.mk (a.toWord.rotate pf.length)
    have hAFWord : aF.toWord = qf ++ pf := by
      rw [FreeGroup.toWord_mk, (cyclicallyReduced_rotate a.toWord hacyc
          pf.length).isReduced.reduce_eq,
        hSplitF, List.rotate_append_length_eq]
    have hAFLength : aF.toWord.length = a.toWord.length := by
      rw [hAFWord, hSplitF, List.length_append, List.length_append]
      omega
    have hAFPrimitive : IsPrimitive aF := ha.rotate pf.length
    have hAFCyclic : FreeGroup.IsCyclicallyReduced aF.toWord := by
      rw [FreeGroup.toWord_mk, (cyclicallyReduced_rotate a.toWord hacyc
          pf.length).isReduced.reduce_eq]
      exact cyclicallyReduced_rotate a.toWord hacyc pf.length
    have hAFNot := rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound r (by omega)
      hprevCore a hacyc hnot pf.length
    have hOldForward : A.toWord = (familyOcc ∅ j).1 ++ (List.replicate 6 aF.toWord).flatten ++
        (tailF ++ R₀) := by
      rw [hAwindow, hSixF, hAFWord]
      simp only [hLc, List.append_assoc]
    have hNewForward : B.toWord = (otherFamilyOcc ∅ (g jK)).1 ++
        (List.replicate 6 aF.toWord).flatten ++ (tailF ++ R₁) := by
      rw [hBwindow, hSixF, hAFWord]
      simp only [hOtherC, List.append_assoc]
    have hWInv : (List.replicate D a⁻¹.toWord).flatten =
        FreeGroup.invRev Qc ++ FreeGroup.invRev u ++ FreeGroup.invRev Pc := by
      have h := congrArg FreeGroup.invRev hWc
      simpa only [W₀, invRev_flatten_replicate, ← FreeGroup.toWord_inv, FreeGroup.invRev_append,
        List.append_assoc] using h
    have hRoomInv : (FreeGroup.invRev Qc).length + 6 * a⁻¹.toWord.length < D * a⁻¹.toWord.length :=
        by
      have h := congrArg List.length hWc
      simp only [W₀, List.length_append, PowerRemainder.length_flatten_replicate] at h
      simp only [FreeGroup.invRev_length, FreeGroup.toWord_inv]
      omega
    have hAInvNonempty : a⁻¹.toWord ≠ [] := by
      apply List.length_pos_iff.mp
      simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hapos
    obtain ⟨pi, qi, tailI, hSplitI, hSixI⟩ := exists_six_rotated_copies_after_prefix a⁻¹.toWord
      (FreeGroup.invRev Qc) D hAInvNonempty (by omega)
      ⟨FreeGroup.invRev u ++ FreeGroup.invRev Pc, by simpa only [List.append_assoc] using
          hWInv.symm⟩ hRoomInv
    have hSixIWindow : FreeGroup.invRev W₀ = FreeGroup.invRev Qc ++
        (List.replicate 6 (qi ++ pi)).flatten ++ tailI := by
      simpa only [W₀, invRev_flatten_replicate, ← FreeGroup.toWord_inv] using hSixI
    have hAInvCyclic := cyclicallyReduced_inv a hacyc
    have hAInvNot : a⁻¹ ^ n ∉ (⋃ i ≤ r, relators n i) := by
      intro hInv
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hInv
      obtain ⟨hir, hmem⟩ := Set.mem_iUnion.mp hi
      have hBack : (a⁻¹ ^ n)⁻¹ ∈ relators n i := by
        by_cases hi0 : i = 0
        · subst i
          rw [relators_zero, Set.mem_singleton_iff] at hmem ⊢
          rw [hmem, inv_one]
        · exact relators_inv_of_core n i (by omega) (by omega) (fun k hk => hprevCore k (by omega))
            _ hmem
      exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hir, by simpa only [inv_pow,
          inv_inv] using hBack⟩⟩)
    let aI := FreeGroup.mk (a⁻¹.toWord.rotate pi.length)
    have hAIWord : aI.toWord = qi ++ pi := by
      rw [FreeGroup.toWord_mk, (cyclicallyReduced_rotate a⁻¹.toWord hAInvCyclic
          pi.length).isReduced.reduce_eq,
        hSplitI, List.rotate_append_length_eq]
    have hAILength : aI.toWord.length = a.toWord.length := by
      have hlen := congrArg List.length hSplitI
      simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length, List.length_append] at hlen
      rw [hAIWord, List.length_append]
      omega
    have hAIPrimitive : IsPrimitive aI := ha.inv.rotate pi.length
    have hAICyclic : FreeGroup.IsCyclicallyReduced aI.toWord := by
      rw [FreeGroup.toWord_mk, (cyclicallyReduced_rotate a⁻¹.toWord hAInvCyclic
          pi.length).isReduced.reduce_eq]
      exact cyclicallyReduced_rotate a⁻¹.toWord hAInvCyclic pi.length
    have hAINot := rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound r (by omega)
      hprevCore a⁻¹ hAInvCyclic hAInvNot pi.length
    have hOldInverse : A⁻¹.toWord = FreeGroup.invRev (familyOcc ∅ j).2.2 ++
        (List.replicate 6 aI.toWord).flatten ++ (tailI ++ FreeGroup.invRev H₀) := by
      rw [FreeGroup.toWord_inv, hAwindow]
      simp only [FreeGroup.invRev_append]
      rw [hSixIWindow, hAIWord]
      simp only [hRc, FreeGroup.invRev_append, List.append_assoc]
    have hNewInverse : B⁻¹.toWord = FreeGroup.invRev (otherFamilyOcc ∅ (g jK)).2.2 ++
        (List.replicate 6 aI.toWord).flatten ++ (tailI ++ FreeGroup.invRev newHead) := by
      rw [FreeGroup.toWord_inv, hBwindow]
      simp only [FreeGroup.invRev_append]
      rw [hSixIWindow, hAIWord]
      simp only [hOtherC, FreeGroup.invRev_append, List.append_assoc]
    have hCubeSimple (S : Finset (Fin K)) (i : Fin K) :
        (signedOcc (S.image f) (f i)).2.1 = (otherSignedOcc (S.image g) (g i)).2.1 ∧
        signedRoots (S.image f) (f i) = otherSignedRoots (S.image g) (g i) := by
      obtain ⟨middle, _hWord, _hOtherWord, hMarks, _hBound, _hOtherBound⟩ := hCube S
      obtain ⟨P, _hL, _hOtherL, hBody, hRoot⟩ := hMarks i
      exact ⟨hBody, hRoot⟩
    have hRows (i : Fin K) (hi0 : 0 < i.val) (hiNext : i.val + 1 < K) :=
      rank_neighbor_rows_eq_of_signed_window_cube hData.signed hRun.signed hData.tables hRun.tables
        f g hCubeSimple i (neighbor_mask_image_of_consecutive_indices f oldBase hF i hi0 hiNext)
          (neighbor_mask_image_of_consecutive_indices g newBase hG i hi0 hiNext)
    have hCosts (i : Fin K) (hi0 : 0 < i.val) (hiNext : i.val + 1 < K) (l own q : Bool) :
        otherCost (g i) l own q = cost (f i) l own q := ((hRows i hi0 hiNext).2 own (l, q)).2
    have hEdges := rank_interactions_eq_of_signed_window_cube hData.signed hRun.signed
      rankCertificationSequence interacts otherInteracts allowedLeft allowedRight otherAllowedLeft
          otherAllowedRight
      hData.policy hRun.policy f g hf.injective hg.injective (fun S i => (hCubeSimple S i).1)
    have hNewRefF : (otherFamilyOcc ∅ (g k₇)).1.length = (otherFamilyOcc ∅ (g jK)).1.length +
        a.toWord.length := by
      simp only [hOther₇, hOtherC, List.length_append]
      omega
    have hNewFifthF : (otherFamilyOcc ∅ (g k₁₁)).1.length = (otherFamilyOcc ∅ (g jK)).1.length + 5 *
        a.toWord.length := by
      simp only [hOther₁₁, hOtherC, List.length_append]
      omega
    have hOldRefI : (FreeGroup.invRev (familyOcc ∅ i₅).2.2).length =
        (FreeGroup.invRev (familyOcc ∅ j).2.2).length + a.toWord.length := by
      simp only [FreeGroup.invRev_length, hR₅, hRc, List.length_append]
      omega
    have hOldFifthI : (FreeGroup.invRev (familyOcc ∅ i₁).2.2).length =
        (FreeGroup.invRev (familyOcc ∅ j).2.2).length + 5 * a.toWord.length := by
      simp only [FreeGroup.invRev_length, hR₁, hRc, List.length_append]
      omega
    have hNewRefI : (FreeGroup.invRev (otherFamilyOcc ∅ (g k₅)).2.2).length =
        (FreeGroup.invRev (otherFamilyOcc ∅ (g jK)).2.2).length + a.toWord.length := by
      simp only [FreeGroup.invRev_length, hOther₅, hOtherC, List.length_append]
      omega
    have hNewFifthI : (FreeGroup.invRev (otherFamilyOcc ∅ (g k₁)).2.2).length =
        (FreeGroup.invRev (otherFamilyOcc ∅ (g jK)).2.2).length + 5 * a.toWord.length := by
      simp only [FreeGroup.invRev_length, hOther₁, hOtherC, List.length_append]
      omega
    have hOldRefF : (familyOcc ∅ i₇).1.length = (familyOcc ∅ j).1.length + a.toWord.length := by
      rw [hStart₇, hCenterStart]
      exact (periodic_adjacent_anchor_arithmetic start₀ a.toWord.length).2.1
    have hOldPreviousStart : (familyOcc ∅ i₅).1.length + a.toWord.length = (familyOcc ∅ j).1.length
        := by
      rw [hStart₅, hCenterStart]
      exact (periodic_adjacent_anchor_arithmetic start₀ a.toWord.length).1
    have hAnchorOrder := periodic_adjacent_anchor_order
      (fun i => (familyOcc ∅ (f i)).1.length) (hData.family.ordered.comp hf) k₅ jK k₇
      a.toWord.length hapos (by simpa only [hFi₅, hjF] using hOldPreviousStart)
        (by simpa only [hFi₇, hjF] using hOldRefF)
    have hOldFarF : (familyOcc ∅ i₁₁).1.length = (familyOcc ∅ j).1.length + 5 * a.toWord.length :=
        by
      rw [hStart₁₁, hCenterStart]
      exact (periodic_adjacent_anchor_arithmetic start₀ a.toWord.length).2.2
    have hOldRefI' := hOldRefI
    have hNewRefI' := hNewRefI
    have hOldFarI := hOldFifthI
    have hNewFarI := hNewFifthI
    simp only [FreeGroup.invRev_length] at hOldRefI' hNewRefI' hOldFarI hNewFarI
    have hNewBody₇ : (otherFamilyOcc ∅ (g k₇)).2.1 = u := congrArg (fun t => t.2.1) hOther₇
    have hNewBody₅ : (otherFamilyOcc ∅ (g k₅)).2.1 = u := congrArg (fun t => t.2.1) hOther₅
    exact matching_window_of_allowed_rows q phase hTwo hPhasePositive hPhaseLe hSourceStart
      hapos i₀ hRoot₀ i₁ i₅ hBody₅ hRoot₅ i₇ hBody₇ hRoot₇ i₁₁ i₁₂ hStart₀ hStart₁ K oldBase
      newBase f g jK hF hG hf hg hjF hjPrevious hjNext hOriginal bGuard cGuard H H' T T'
      hbGuardRoot hbGuard hcGuard hCube k₁ hFi₁ k₅ hFi₅ k₇ hFi₇ k₁₁ hFi₁₁ Pc Qc hOtherC Q₁ Q₅ P₇
      P₁₁ hPcLength pf tailF hAFLength hAFPrimitive hAFCyclic hAFNot hOldForward hNewForward pi
      tailI hAILength hAIPrimitive hAICyclic hAINot hOldInverse hNewInverse hRows hCosts hEdges
      hNewRefF hNewFifthF hOldRefF hOldPreviousStart hAnchorOrder hOldFarF hOldRefI' hNewRefI'
      hOldFarI hNewFarI hNewBody₇ hNewBody₅

/-- The original projection, preserving its checked comparison interface. -/
theorem exists_rank_data_matching_periodic_window (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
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
    (hData : RankWinnerComparisonDataHypotheses m n r N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hRun : RankWinnerComparisonDataHypotheses m n r M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners)
    (hA : A ∈ canonicalWords n (r - 1))
    (a L R : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (newHead newTail : List (Fin m × Bool))
    (hBword : B.toWord = newHead ++ (List.replicate 15 a.toWord).flatten ++ newTail)
    (j : Fin N)
    (hDeepLeft : L.toWord.length + 6 * a.toWord.length < (familyOcc ∅ j).1.length)
    (hDeepRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + (Npow - 6) * a.toWord.length) :
    ∃ (otherJ : Fin M) (q phase : ℕ),
      0 < phase ∧ phase ≤ a.toWord.length ∧
      (familyOcc ∅ j).1.length = L.toWord.length + q * a.toWord.length + phase ∧
      (otherFamilyOcc ∅ otherJ).1.length = newHead.length + 6 * a.toWord.length + phase ∧
      (otherFamilyOcc ∅ otherJ).2.1 = (familyOcc ∅ j).2.1 ∧
      otherFamilyRoots ∅ otherJ = familyRoots ∅ j ∧
      lengths j = otherLengths otherJ ∧
      (∀ (own : Bool) (p : Bool × Bool),
        (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin N =>
            (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1 =
        (otherSignedOcc (if own then insert otherJ (Finset.univ.filter (fun i : Fin M =>
          (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin M =>
            (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true))) otherJ).2.1) ∧
      (∀ bit, (allowedLeft j bit ↔ otherAllowedLeft otherJ bit) ∧
        (allowedRight j bit ↔ otherAllowedRight otherJ bit)) ∧
      ∃ (K oldBase newBase : ℕ) (f : Fin K → Fin N) (g : Fin K → Fin M) (jK : Fin K),
        (∀ i, (f i).val = oldBase + i.val) ∧ (∀ i, (g i).val = newBase + i.val) ∧
        StrictMono f ∧ StrictMono g ∧ f jK = j ∧ g jK = otherJ ∧ 0 < jK.val ∧ jK.val + 1 < K ∧
        ∃ (b c : FreeGroup (Fin m)) (H H' R R' : List (Fin m × Bool)),
          b = familyRoots ∅ j ∧ b ^ n ∈ relators n r ∧ c ^ n ∈ relators n r ∧
          ∀ T : Finset (Fin K), ∃ middle : List (Fin m × Bool),
            (words (T.image f)).toWord = H ++ (List.replicate 15 b.toWord).flatten ++
              middle ++ (List.replicate 15 c.toWord).flatten ++ R ∧
            (otherWords (T.image g)).toWord = H' ++ (List.replicate 15 b.toWord).flatten ++
              middle ++ (List.replicate 15 c.toWord).flatten ++ R' ∧
            (∀ i, ∃ P : List (Fin m × Bool),
              (signedOcc (T.image f) (f i)).1 = H ++ P ∧ (otherSignedOcc (T.image g) (g i)).1 =
                  H' ++ P ∧
              (signedOcc (T.image f) (f i)).2.1 = (otherSignedOcc (T.image g) (g i)).2.1 ∧
              signedRoots (T.image f) (f i) = otherSignedRoots (T.image g) (g i)) ∧
            (∀ i, H.length < (signedOcc (T.image f) (f i)).1.length ∧
              (signedOcc (T.image f) (f i)).1.length + (signedOcc (T.image f) (f i)).2.1.length <
                H.length + ((List.replicate 15 b.toWord).flatten ++ middle ++ (List.replicate 15
                    c.toWord).flatten).length) ∧
            (∀ i, H'.length < (otherSignedOcc (T.image g) (g i)).1.length ∧
              (otherSignedOcc (T.image g) (g i)).1.length + (otherSignedOcc (T.image g)
                  (g i)).2.1.length <
                H'.length + ((List.replicate 15 b.toWord).flatten ++ middle ++ (List.replicate 15
                    c.toWord).flatten).length) := by
  obtain ⟨otherJ, q, phase, hPhase, hPhaseLe, hSourceStart, hTargetStart, hBody, hRoot,
    hLength, hRows, hAllowed, K, oldBase, newBase, f, g, jK, hF, hG, hf, hg,
    hjF, hjG, hPrevious, hNext, _previous, _next, _hPreviousOrder, _hNextOrder,
    _hPreviousBody, _hNextBody, _hPreviousRoot, _hNextRoot, _hPreviousStart, _hNextStart,
    b, c, H, H', T, T', hbRoot, hb, hc, hCube⟩ :=
    exists_rank_data_matching_periodic_window_with_anchors m n hm hn hbound r hr triangles hprev A
        B N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
      otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
          otherSideCoreRoots
      otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
      hData hRun hA a L R Npow hNpow ha hnot hAword newHead newTail hBword j hDeepLeft hDeepRight
  exact ⟨otherJ, q, phase, hPhase, hPhaseLe, hSourceStart, hTargetStart, hBody, hRoot,
    hLength, hRows, hAllowed, K, oldBase, newBase, f, g, jK, hF, hG, hf, hg,
    hjF, hjG, hPrevious, hNext, b, c, H, H', T, T', hbRoot, hb, hc, hCube⟩

/-- Actual winner bits at equal deep periodic phases agree, including
physical ties. This is the choice transport used before parallel turns. -/
theorem exists_rank_winner_matching_periodic_window (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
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
    (hData : RankWinnerRunHypotheses m n r N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hRun : RankWinnerRunHypotheses m n r M B otherLengths otherCores otherCoreRoots otherWords
        otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    (hA : A ∈ canonicalWords n (r - 1))
    (a L R : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (newHead newTail : List (Fin m × Bool))
    (hBword : B.toWord = newHead ++ (List.replicate 15 a.toWord).flatten ++ newTail)
    (j : Fin N)
    (hDeepLeft : L.toWord.length + 6 * a.toWord.length < (familyOcc ∅ j).1.length)
    (hDeepRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + (Npow - 6) * a.toWord.length) :
    ∃ (otherJ : Fin M) (q phase : ℕ),
      0 < phase ∧ phase ≤ a.toWord.length ∧
      (familyOcc ∅ j).1.length = L.toWord.length + q * a.toWord.length + phase ∧
      (otherFamilyOcc ∅ otherJ).1.length = newHead.length + 6 * a.toWord.length + phase ∧
      (otherFamilyOcc ∅ otherJ).2.1 = (familyOcc ∅ j).2.1 ∧
      otherFamilyRoots ∅ otherJ = familyRoots ∅ j ∧ otherLengths otherJ = lengths j ∧
      choice j.val = otherChoice otherJ.val := by
  obtain ⟨otherJ, q, phase, hPhase, hPhaseLe, hSourceStart, hTargetStart, hBody, hRoot,
    hLength, _hRows, hAllowed, K, oldBase, newBase, f, g, jK, hF, hG, _hf, _hg,
    hjF, hjG, hPrevious, hNext, b, c, H, H', T, T', _hbRoot, _hb, _hc, hCube⟩ :=
    exists_rank_data_matching_periodic_window m n hm hn hbound r hr triangles hprev A B N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
      otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
          otherSideCoreRoots
      otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
      hData.toRankWinnerComparisonDataHypotheses hRun.toRankWinnerComparisonDataHypotheses
      hA a L R Npow hNpow ha hnot hAword newHead newTail hBword j hDeepLeft hDeepRight
  have hChoice := rank_winner_choices_eq_of_matching_guarded_window
    m n hm hn hbound r hr triangles hprev A B N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
      otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
          otherSideCoreRoots
      otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice
          otherChoice
      hData hRun f g oldBase newBase hF hG jK hPrevious hNext b c H H' T T' hCube
      (by simpa only [hjF, hjG] using hAllowed)
  refine ⟨otherJ, q, phase, hPhase, hPhaseLe, hSourceStart, hTargetStart, hBody, hRoot,
    hLength.symm, ?_⟩
  simpa only [hjF, hjG] using hChoice

/-- A concrete next ambient-period translate in the SAME actual source run
has the same winner bit. The extra four right periods only provide the
actual fifteen-period comparison window; no terminal label is invented. -/
theorem exists_rank_winner_periodic_successor (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (N : ℕ)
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
    (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n r N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hA : A ∈ canonicalWords n (r - 1))
    (a L R : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (j : Fin N)
    (hDeepLeft : L.toWord.length + 6 * a.toWord.length < (familyOcc ∅ j).1.length)
    (hDeepRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + (Npow - 10) * a.toWord.length) :
    ∃ next : Fin N,
      (familyOcc ∅ next).1.length = (familyOcc ∅ j).1.length + a.toWord.length ∧
      (familyOcc ∅ next).2.1 = (familyOcc ∅ j).2.1 ∧
      familyRoots ∅ next = familyRoots ∅ j ∧ lengths next = lengths j ∧
      choice next.val = choice j.val := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hRightSix : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + (Npow - 6) * a.toWord.length := by
    have hCopies := Nat.mul_le_mul_right a.toWord.length (show Npow - 10 ≤ Npow - 6 by omega)
    omega
  have hFirstWord : A.toWord = L.toWord ++ (List.replicate 15 a.toWord).flatten ++
      ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord) := by
    have hSplit : (List.replicate Npow a.toWord).flatten =
        (List.replicate 15 a.toWord).flatten ++ (List.replicate (Npow - 15) a.toWord).flatten := by
      rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hNpow]
    simpa only [hSplit, List.append_assoc] using hAword
  obtain ⟨_reference, q, phase, hPhase, hPhaseLe, hStart, _hReferenceStart,
    _hReferenceBody, _hReferenceRoot, _hReferenceLength, _hReferenceChoice⟩ :=
    exists_rank_winner_matching_periodic_window m n hm hn hbound r hr triangles hprev A A N N
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners choice choice hRun hRun
      hA a L R Npow hNpow ha hnot hAword L.toWord
      ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord) hFirstWord j hDeepLeft hRightSix
  have hq : 6 ≤ q := by
    by_contra hSmall
    have hMul := Nat.mul_le_mul_right a.toWord.length (show q ≤ 5 by omega)
    omega
  have hqUpper : q < Npow - 10 := by
    apply (Nat.mul_lt_mul_right hapos).mp
    omega
  have hFit : (q - 5) + 15 ≤ Npow := by omega
  let H := L.toWord ++ (List.replicate (q - 5) a.toWord).flatten
  let T := (List.replicate (Npow - ((q - 5) + 15)) a.toWord).flatten ++ R.toWord
  have hWindow : A.toWord = H ++ (List.replicate 15 a.toWord).flatten ++ T := by
    have hSplit : (List.replicate Npow a.toWord).flatten =
        (List.replicate (q - 5) a.toWord).flatten ++ (List.replicate 15 a.toWord).flatten ++
          (List.replicate (Npow - ((q - 5) + 15)) a.toWord).flatten := by
      conv_lhs => rw [show Npow = ((q - 5) + 15) + (Npow - ((q - 5) + 15)) by omega]
      rw [List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append]
    simpa only [H, T, hSplit, List.append_assoc] using hAword
  obtain ⟨next, q', phase', hPhase', hPhaseLe', hStart', hNextStart,
    hBody, hRoot, hLength, hChoice⟩ :=
    exists_rank_winner_matching_periodic_window m n hm hn hbound r hr triangles hprev A A N N
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners choice choice hRun hRun
      hA a L R Npow hNpow ha hnot hAword H T hWindow j hDeepLeft hRightSix
  have hqEq : q = q' := by
    rcases lt_trichotomy q q' with hlt | heq | hgt
    · have hMul := Nat.mul_le_mul_right a.toWord.length (show q + 1 ≤ q' by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hMul
      omega
    · exact heq
    · have hMul := Nat.mul_le_mul_right a.toWord.length (show q' + 1 ≤ q by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hMul
      omega
  have hPhaseEq : phase = phase' := by rw [← hqEq] at hStart'; omega
  have hShift : (familyOcc ∅ next).1.length = (familyOcc ∅ j).1.length + a.toWord.length := by
    rw [hNextStart, ← hPhaseEq, hStart]
    dsimp only [H]
    simp only [List.length_append, PowerRemainder.length_flatten_replicate]
    have hMul : (q - 5) * a.toWord.length + 5 * a.toWord.length = q * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 5 ≤ q)]
    omega
  exact ⟨next, hShift, hBody, hRoot, hLength, hChoice.symm⟩

end BurnsideX.Proof
