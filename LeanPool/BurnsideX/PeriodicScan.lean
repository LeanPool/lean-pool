/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Algebra.Order.Field.Rat

/-! # Finite scan bounds for periodic comparison windows

These order and index lemmas are independent of the rank construction.
-/

@[expose] public section

namespace BurnsideX.Proof

/-- A forward scan may stop at the last retained reference when that reference
has a further interior successor. A strict stop needs no additional label gap. -/
theorem periodic_scan_forward_index_room
    {base j far K t : Nat} (hfar : far < K)
    (hstop : base + j + t < base + far ∨
      (base + j + t ≤ base + far ∧ far + 1 < K)) :
    j + t + 1 < K := by
  cases hstop with
  | inl h =>
    rw [Nat.add_assoc] at h
    exact Nat.lt_of_le_of_lt
      (Nat.succ_le_of_lt (Nat.lt_of_add_lt_add_left h)) hfar
  | inr h =>
    have hle := h.1
    rw [Nat.add_assoc] at hle
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.le_of_add_le_add_left hle) 1) h.2

/-- The corresponding reverse scan retains an interior successor
when its non-strict stopping reference has an interior predecessor. -/
theorem periodic_scan_reverse_index_room
    {base j far N K t : Nat} (hj : j < K) (hjN : base + j < N)
    (hfarN : base + far < N)
    (hstop : N - (base + j + 1) + t < N - (base + far + 1) ∨
      (N - (base + j + 1) + t ≤ N - (base + far + 1) ∧ 0 < far)) :
    K - (j + 1) + t + 1 < K := by
  have hjSum : base + 1 + j ≤ N := by
    rw [Nat.add_right_comm]
    exact Nat.succ_le_of_lt hjN
  have hjSub : j ≤ N - (base + 1) := Nat.le_sub_of_add_le' hjSum
  have hBack : N - (base + j + 1) + j = N - (base + 1) := by
    rw [Nat.add_right_comm base j 1, ← Nat.sub_sub]
    exact Nat.sub_add_cancel hjSub
  have hTerminal : N - (base + j + 1) + t < N - (base + 1) := by
    cases hstop with
    | inl h =>
      have hbase : base + 1 ≤ base + far + 1 :=
        Nat.add_le_add_right (Nat.le_add_right base far) 1
      exact Nat.lt_of_lt_of_le h (Nat.sub_le_sub_left hbase N)
    | inr h =>
      have hbase : base + 1 < base + far + 1 :=
        Nat.add_lt_add_right (Nat.lt_add_of_pos_right h.2) 1
      have hbaseN : base + 1 < N :=
        Nat.lt_of_lt_of_le hbase (Nat.succ_le_of_lt hfarN)
      exact Nat.lt_of_le_of_lt h.1 (Nat.sub_lt_sub_left hbaseN hbase)
  rw [← hBack] at hTerminal
  have ht : t < j := Nat.lt_of_add_lt_add_left hTerminal
  calc
    K - (j + 1) + t + 1 = K - (j + 1) + (t + 1) := Nat.add_assoc _ _ _
    _ ≤ K - (j + 1) + j := Nat.add_le_add_left (Nat.succ_le_of_lt ht) _
    _ < K - (j + 1) + (j + 1) := Nat.add_lt_add_left (Nat.lt_succ_self j) _
    _ = K := Nat.sub_add_cancel (Nat.succ_le_of_lt hj)

/-- A physical period containing at least two labels leaves a successor after
the fourth-period mark before the fifth-period boundary. -/
theorem periodic_fourth_label_has_successor_of_gap
    {first fourth fifth outer period : Nat}
    (hFourth : fourth = first + 4 * period)
    (hFifth : fifth = first + 5 * period)
    (hPeriod : 2 ≤ period) (hOuter : fifth ≤ outer) :
    fourth + 1 < outer := by
  have hgap : 1 < period := hPeriod
  have hstep : fourth + period = fifth := by
    rw [hFourth, hFifth, Nat.add_assoc, ← Nat.succ_mul]
  have hlt : fourth + 1 < fifth := hstep ▸ Nat.add_lt_add_left hgap fourth
  exact Nat.lt_of_lt_of_le hlt hOuter

/-- Three adjacent equalities identify the four interior tables of a
six-label window. -/
theorem periodic_four_rows_of_adjacent_matches
    (cost : Fin 6 → Bool → Bool → Bool → ℚ)
    (hPairs : ∀ (q : Fin 3) l o z,
      cost q.succ.castSucc.castSucc l o z = cost q.succ.succ.castSucc l o z) :
    ∀ (q : Fin 4) l o z, cost q.succ.castSucc l o z = cost 1 l o z := by
  intro q l o z
  refine Fin.cases rfl (fun q => ?_) q
  refine Fin.cases (hPairs 0 l o z).symm (fun q => ?_) q
  refine Fin.cases ((hPairs 1 l o z).symm.trans (hPairs 0 l o z).symm) (fun q => ?_) q
  refine Fin.cases ((hPairs 2 l o z).symm.trans
    ((hPairs 1 l o z).symm.trans (hPairs 0 l o z).symm)) (fun q => Fin.elim0 q) q

/-- Four successor tables listed by consecutive labels cover every actual
label between the first and fourth successor, including both endpoints. -/
theorem periodic_four_row_table_at_consecutive_labels
    {J start : ℕ} (w : Fin 6 → Fin J) (hValues : ∀ q, (w q).val = start + q.val)
    (cost : Fin J → Bool → Bool → Bool → ℚ)
    (hTables : ∀ (q : Fin 4) l o z, cost (w q.succ.castSucc) l o z = cost (w 1) l o z)
    (i : Fin J) (hFirst : start + 1 ≤ i.val) (hFourth : i.val ≤ start + 4) :
    ∀ l o z, cost i l o z = cost (w 1) l o z := by
  let k := i.val - start
  have hStart : start ≤ i.val := (Nat.le_succ start).trans hFirst
  have hSum : start + k = i.val := Nat.add_sub_of_le hStart
  have hOne : 1 ≤ k := by
    have h := hFirst
    rw [← hSum] at h
    exact Nat.le_of_add_le_add_left h
  have hFour : k ≤ 4 := by
    have h := hFourth
    rw [← hSum] at h
    exact Nat.le_of_add_le_add_left h
  have hPositive : 0 < k := Nat.lt_of_lt_of_le (Nat.succ_pos 0) hOne
  let q : Fin 4 := ⟨k - 1, (Nat.sub_lt hPositive (Nat.succ_pos 0)).trans_le hFour⟩
  have hLabel : w q.succ.castSucc = i := by
    apply Fin.ext
    rw [hValues]
    change start + (k - 1 + 1) = i.val
    rw [Nat.sub_add_cancel hOne]
    exact hSum
  intro l o z
  rw [← hLabel]
  exact hTables q l o z

/-- A minimizing row of a rectangular two-by-two table minimizes in both
columns. This is the initial comparison used by a certification scan. -/
theorem periodic_rectangle_minimum_at_all_columns
    (cost : Bool → Bool → ℚ)
    (hRectangle : cost false false + cost true true = cost true false + cost false true)
    (row sample : Bool) (hMinimum : cost row sample ≤ cost (!row) sample) (column : Bool) :
    cost row column ≤ cost (!row) column := by
  have transfer (a b c d : ℚ) (h : a + d = c + b) (hRow : a ≤ c) : b ≤ d :=
    le_of_add_le_add_left (h.symm.trans_le (add_le_add hRow le_rfl))
  cases row with
  | false =>
    cases sample with
    | false =>
      cases column with
      | false => exact hMinimum
      | true => exact transfer _ _ _ _ hRectangle hMinimum
    | true =>
      cases column with
      | false =>
        exact transfer _ _ _ _
          ((add_comm _ _).trans (hRectangle.symm.trans (add_comm _ _))) hMinimum
      | true => exact hMinimum
  | true =>
    cases sample with
    | false =>
      cases column with
      | false => exact hMinimum
      | true => exact transfer _ _ _ _ hRectangle.symm hMinimum
    | true =>
      cases column with
      | false =>
        exact transfer _ _ _ _
          ((add_comm _ _).trans (hRectangle.trans (add_comm _ _))) hMinimum
      | true => exact hMinimum

/-- A successful scan through equal local tables has at most two rows
when its first threshold is high. All continuing rows have the same own
orientation. Initial minimization then makes the opposite right column high;
the last continuing row forces that same orientation at the terminal, where
the two-sided terminal test contradicts success. -/
theorem periodic_first_high_terminal_low_scan_length_le_two
    (cost : Bool → Bool → Bool → ℚ) (low high : ℚ)
    (t : ℕ) (g : ℕ → Bool) (threshold : ℕ → ℚ)
    (hUnique : ∀ l o q l' o' q', low < cost l o q → low < cost l' o' q' → o = o')
    (hBounds : ∀ q, 1 ≤ q → q ≤ t → low ≤ threshold q ∧ threshold q ≤ high)
    (hFirst : threshold 1 = high)
    (hInitial : ∀ q, cost (g 0) (g 1) q ≤ cost (g 1) (g 1) q)
    (hRows : ∀ q, 1 ≤ q → q < t →
      cost (g (q - 1)) (g q) (g (q + 1)) ≤ threshold q ∧
        threshold q < cost (g (q - 1)) (g q) (!(g (q + 1))))
    (hTerminal : ∀ q, cost (g (t - 1)) (g t) q ≤ threshold t) :
    t ≤ 2 := by
  apply Nat.le_of_not_gt
  intro hLong
  have hOneTwo : 1 ≤ 2 := Nat.le_succ 1
  have hOneLess : 1 < t := Nat.lt_of_le_of_lt hOneTwo hLong
  have hOneLe : 1 ≤ t := hOneLess.le
  have hFirstRow := hRows 1 (Nat.le_refl 1) hOneLess
  have hFirstHigh : low < cost (g 0) (g 1) (!(g 2)) :=
    lt_of_le_of_lt (hBounds 1 (Nat.le_refl 1) hOneLe).1 hFirstRow.2
  have hOwn (q : ℕ) (hq : 1 ≤ q) (hqt : q < t) : g q = g 1 :=
    hUnique (g (q - 1)) (g q) (!(g (q + 1))) (g 0) (g 1) (!(g 2))
      (lt_of_le_of_lt (hBounds q hq hqt.le).1 (hRows q hq hqt).2) hFirstHigh
  have hSecond : g 2 = g 1 := hOwn 2 hOneTwo hLong
  have hHigh : high < cost (g 1) (g 1) (!(g 1)) := by
    have h := hFirstRow.2
    rw [hFirst, hSecond] at h
    exact lt_of_lt_of_le h (hInitial (!(g 1)))
  have hPositive : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le 2) hLong
  have hPrevious : 1 ≤ t - 1 := Nat.le_sub_of_add_le' hLong.le
  have hPreviousPrevious : 1 ≤ t - 2 := Nat.le_sub_of_add_le' hLong
  have hPreviousLess : t - 1 < t := Nat.sub_lt hPositive (Nat.succ_pos 0)
  have hPreviousPreviousLess : t - 2 < t := Nat.sub_lt hPositive (Nat.succ_pos 1)
  have hPreviousOwn := hOwn (t - 1) hPrevious hPreviousLess
  have hPreviousPreviousOwn := hOwn (t - 2) hPreviousPrevious hPreviousPreviousLess
  have hPreviousRow := hRows (t - 1) hPrevious hPreviousLess
  rw [Nat.sub_sub, Nat.sub_add_cancel hOneLe, hPreviousOwn, hPreviousPreviousOwn] at hPreviousRow
  have hTerminalOwn : g t = g 1 := by
    by_cases h : g t = g 1
    · exact h
    · have hOpposite : g t = !(g 1) := Bool.eq_not_of_ne h
      rw [hOpposite] at hPreviousRow
      exact False.elim ((not_lt_of_ge
        (hPreviousRow.1.trans (hBounds (t - 1) hPrevious (Nat.sub_le t 1)).2)) hHigh)
  have hEnd := hTerminal (!(g 1))
  rw [hPreviousOwn, hTerminalOwn] at hEnd
  exact (not_lt_of_ge (hEnd.trans (hBounds t hOneLe (Nat.le_refl t)).2)) hHigh

end BurnsideX.Proof
