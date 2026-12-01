/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.FractionalIntervalIntersectionMass
public import LeanPool.BurnsideX.Proof.Semicanonical.FreeIntervalIntersectionMass
public import Mathlib.Tactic.Linarith

/-! # Actual cyclic cuts through a finite list of costed pieces -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A literal cut of a nonempty list of pieces splits exactly one supplied
piece, retaining both lists of whole pieces in their original order. -/
theorem exists_annotated_piece_at_literal_cut {α : Type*}
    (pieces : List (List α × ℚ)) (hne : pieces ≠ [])
    (X Y : List α) (hcut : (pieces.map Prod.fst).flatten = X ++ Y) :
    ∃ left right : List (List α × ℚ), ∃ v : List α × ℚ, ∃ x y : List α,
      pieces = left ++ v :: right ∧ v.1 = x ++ y ∧
        X = (left.map Prod.fst).flatten ++ x ∧
        Y = y ++ (right.map Prod.fst).flatten := by
  induction pieces generalizing X with
  | nil => exact False.elim (hne rfl)
  | cons v rest ih =>
    have hword : v.1 ++ (rest.map Prod.fst).flatten = X ++ Y := by
      simpa only [List.map_cons, List.flatten_cons] using hcut
    have hPrefixX : X <+: v.1 ++ (rest.map Prod.fst).flatten := ⟨Y, hword.symm⟩
    have hPrefixV : v.1 <+: v.1 ++ (rest.map Prod.fst).flatten := List.prefix_append _ _
    by_cases hlength : X.length ≤ v.1.length
    · obtain ⟨y, hy⟩ := List.prefix_of_prefix_length_le hPrefixX hPrefixV hlength
      have hY : Y = y ++ (rest.map Prod.fst).flatten := by
        apply List.append_cancel_left (as := X)
        simpa only [← hy, List.append_assoc] using hword.symm
      exact ⟨[], rest, v, X, y, rfl, hy.symm, by simp, hY⟩
    · obtain ⟨T, hT⟩ := List.prefix_of_prefix_length_le hPrefixV hPrefixX (by omega)
      have hRest : (rest.map Prod.fst).flatten = T ++ Y := by
        apply List.append_cancel_left (as := v.1)
        simpa only [← hT, List.append_assoc] using hword
      have hRestNe : rest ≠ [] := by
        intro hz
        have hlen := congrArg List.length hT
        have hRestLen := congrArg List.length hRest
        simp only [hz, List.map_nil, List.flatten_nil,
          List.length_nil, List.length_append] at hRestLen
        simp only [List.length_append] at hlen
        omega
      obtain ⟨left, right, w, x, y, hPieces, hw, hLeft, hRight⟩ := ih hRestNe T hRest
      refine ⟨v :: left, right, w, x, y, ?_, hw, ?_, hRight⟩
      · simp only [hPieces, List.cons_append]
      · simp only [← hT, hLeft, List.map_cons, List.flatten_cons, List.append_assoc]

/-- If each whole piece has its stated budget and splitting the single
piece at the actual cyclic cut costs at most `extra`, the total actual
mark mass is bounded by the sum of those budgets plus `extra`. -/
theorem occurrence_sum_le_cyclic_piece_budgets {m : ℕ}
    (A : FreeGroup (Fin m))
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hMarks : ∀ p ∈ s, A.toWord = p.1.1 ++ p.1.2.1 ++ p.1.2.2)
    (pieces : List (List (Fin m × Bool) × ℚ)) (hPiecesNe : pieces ≠ [])
    (extra : ℚ)
    (hWhole : ∀ v ∈ pieces, ∀ P R : List (Fin m × Bool), A.toWord = P ++ v.1 ++ R →
      (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + v.1.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) ≤ v.2)
    (hSplit : ∀ v ∈ pieces, ∀ x y middle : List (Fin m × Bool), v.1 = x ++ y →
      A.toWord = y ++ middle ++ x →
      (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) y.length -
        p.1.1.length : ℕ) : ℚ) / p.2.toWord.length) +
      (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) ((y ++ middle).length + x.length) -
        max p.1.1.length (y ++ middle).length : ℕ) : ℚ) / p.2.toWord.length) ≤ v.2 + extra)
    (hRotation : List.IsRotated (pieces.map Prod.fst).flatten A.toWord) :
    (∑ p ∈ s, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤
      (pieces.map Prod.snd).sum + extra := by
  classical
  obtain ⟨cut, hrotate⟩ := hRotation
  let X := (pieces.map Prod.fst).flatten.take (cut % (pieces.map Prod.fst).flatten.length)
  let Y := (pieces.map Prod.fst).flatten.drop (cut % (pieces.map Prod.fst).flatten.length)
  have hcut : (pieces.map Prod.fst).flatten = X ++ Y := (List.take_append_drop _ _).symm
  have hA : A.toWord = Y ++ X := hrotate.symm.trans List.rotate_eq_drop_append_take_mod
  obtain ⟨left, right, v, x, y, hPieces, hv, hX, hY⟩ :=
    exists_annotated_piece_at_literal_cut pieces hPiecesNe X Y hcut
  let middle := (right.map Prod.fst).flatten ++ (left.map Prod.fst).flatten
  have hWord : A.toWord = y ++ middle ++ x := by
    simpa only [hX, hY, middle, List.append_assoc] using hA
  have hvMem : v ∈ pieces := by rw [hPieces]; simp
  have hmiddle := occurrence_intersection_mass_le_piece_sum A s (right ++ left)
    (fun w hw => hWhole w (by
      rw [hPieces]
      rcases List.mem_append.mp hw with hr | hl
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
      · exact List.mem_append_left _ hl)) y x (by
        simpa only [List.map_append, List.flatten_append, middle] using hWord)
  have hsplit := hSplit v hvMem x y middle hv hWord
  have hFull :
      (∑ p ∈ s, (p.1.2.1.length : ℚ) / p.2.toWord.length) =
      ∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (0 + (y ++ middle ++ x).length) -
        max p.1.1.length 0 : ℕ) : ℚ) / p.2.toWord.length := by
    apply Finset.sum_congr rfl
    intro p hp
    have hlen := congrArg List.length ((hMarks p hp).symm.trans hWord)
    simp only [List.length_append] at hlen
    have hmass : min (p.1.1.length + p.1.2.1.length) (0 + (y ++ middle ++ x).length) -
        max p.1.1.length 0 = p.1.2.1.length := by
      simp only [List.length_append]
      omega
    rw [hmass]
  rw [hFull]
  have hMassSplit := occurrence_intersection_mass_append ([] : List (Fin m × Bool))
    y (middle ++ x) s
  have hMassMiddle := occurrence_intersection_mass_append y middle x s
  simp only [List.length_nil, Nat.zero_add, Nat.max_zero, List.nil_append] at hMassSplit
  simp only [List.length_append] at hMassMiddle
  have hBudget : (pieces.map Prod.snd).sum =
      (left.map Prod.snd).sum + v.2 + (right.map Prod.snd).sum := by
    simp only [hPieces, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    exact (add_assoc _ _ _).symm
  simp only [List.map_append, List.sum_append, List.flatten_append] at hmiddle
  simp only [middle, List.length_append, Nat.add_assoc] at hmiddle hsplit hMassSplit hMassMiddle
  rw [hBudget]
  simp only [middle, List.length_append, Nat.add_assoc, Nat.zero_add, Nat.max_zero]
  linarith only [hmiddle, hsplit, hMassSplit, hMassMiddle]

/-- Free pieces have budget thirty; a fractional piece has the maximum
of its own measure plus thirty-two and sixty-four. The same budgets work
after every actual cyclic cut: the split piece is measured at the two
word edges, where each boundary allowance is halved. -/
theorem rank_occurrence_sum_le_rotated_piece_budgets (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (pieces : List (List (Fin m × Bool) × ℚ)) (hPiecesNe : pieces ≠ [])
    (hPiece : ∀ v ∈ pieces,
      (v.2 = 30 ∧ ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
        ¬(List.replicate 15 b.toWord).flatten <:+: v.1) ∨
      ∃ a : FreeGroup (Fin m), ∃ K : ℕ, a ^ n ∈ relators n r ∧
        v.1 <:+: (List.replicate K a.toWord).flatten ∧
        max ((v.1.length : ℚ) / a.toWord.length + 32) 64 ≤ v.2)
    (hRotation : List.IsRotated (pieces.map Prod.fst).flatten A.toWord) :
    (∑ p ∈ s, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤ (pieces.map Prod.snd).sum := by
  classical
  have hWhole : ∀ v ∈ pieces, ∀ P R : List (Fin m × Bool), A.toWord = P ++ v.1 ++ R →
      (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + v.1.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) ≤ v.2 := by
    intro v hv P R hword
    rcases hPiece v hv with ⟨hbudget, hfree⟩ | ⟨a, K, ha, hperiod, hbudget⟩
    · rw [hbudget]
      exact (rank_free_interval_intersection_mass_lt_thirty
        m n hm hn hbound r hr hprev A P v.1 R hword hfree s hdata).le
    · exact (rank_fractional_interval_intersection_mass_lt
        m n hm hn hbound r hr hprev A P v.1 R hword s hdata a ha K hperiod).le.trans hbudget
  have hSplit : ∀ v ∈ pieces, ∀ x y middle : List (Fin m × Bool), v.1 = x ++ y →
      A.toWord = y ++ middle ++ x →
      (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) y.length -
        p.1.1.length : ℕ) : ℚ) / p.2.toWord.length) +
      (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) ((y ++ middle).length + x.length) -
        max p.1.1.length (y ++ middle).length : ℕ) : ℚ) / p.2.toWord.length) ≤ v.2 + 0 := by
    intro v hv x y middle hword hA
    have hx : x <:+: v.1 := ⟨[], y, by simpa only [List.nil_append] using hword.symm⟩
    have hy : y <:+: v.1 := ⟨x, [], by simpa only [List.append_nil] using hword.symm⟩
    rcases hPiece v hv with ⟨hbudget, hfree⟩ | ⟨a, K, ha, hperiod, hbudget⟩
    · have hleft := rank_edge_free_interval_intersection_mass_lt_fifteen
        m n hm hn hbound r hr hprev A [] y (middle ++ x)
          (by simpa only [List.nil_append, List.append_assoc] using hA)
          (fun b hb hIn => hfree b hb (hIn.trans hy)) s hdata (Or.inl rfl)
      have hright := rank_edge_free_interval_intersection_mass_lt_fifteen
        m n hm hn hbound r hr hprev A (y ++ middle) x []
          (by simpa only [List.append_nil] using hA)
          (fun b hb hIn => hfree b hb (hIn.trans hx)) s hdata (Or.inr rfl)
      simp only [List.length_nil, Nat.zero_add, Nat.max_zero] at hleft
      rw [hbudget, add_zero]
      have hsum := add_lt_add hleft hright
      norm_num at hsum
      simpa only [List.length_append] using hsum.le
    · have hleft := rank_edge_fractional_interval_intersection_mass_lt
        m n hm hn hbound r hr hprev A [] y (middle ++ x)
          (by simpa only [List.nil_append, List.append_assoc] using hA) s hdata
          a ha K (hy.trans hperiod) (Or.inl rfl)
      have hright := rank_edge_fractional_interval_intersection_mass_lt
        m n hm hn hbound r hr hprev A (y ++ middle) x []
          (by simpa only [List.append_nil] using hA) s hdata
          a ha K (hx.trans hperiod) (Or.inr rfl)
      simp only [List.length_nil, Nat.zero_add, Nat.max_zero] at hleft
      have hmeasure : (y.length : ℚ) / a.toWord.length + (x.length : ℚ) / a.toWord.length =
          (v.1.length : ℚ) / a.toWord.length := by
        simp only [hword, List.length_append, Nat.cast_add, add_div, add_comm]
      have hsum := add_lt_add hleft hright
      have hboundPiece := (le_max_left ((v.1.length : ℚ) / a.toWord.length + 32) 64).trans hbudget
      linarith only [hsum, hmeasure, hboundPiece]
  simpa only [add_zero] using occurrence_sum_le_cyclic_piece_budgets A s
    (fun p hp => ((isMaximalRankOccurrence_iff n r A _ _ _).mp (hdata p hp).1).2.1)
    pieces hPiecesNe 0 hWhole hSplit hRotation

end BurnsideX.Proof
