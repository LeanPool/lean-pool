/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Word.RankAdjacent

/-! # Bounds on paired periodic pieces around a cyclic word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations
theorem rank_occurrence_sum_le_paired_piece_budgets (m n : ℕ)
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
      (∃ U V : List (Fin m × Bool), v.1 = U ++ V ∧ v.2 = 46 ∧
        (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r → ¬(List.replicate 15 b.toWord).flatten
            <:+: U) ∧
        (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r → ¬(List.replicate 15 b.toWord).flatten
            <:+: V)) ∨
      (v.2 = 30 ∧ ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
        ¬(List.replicate 15 b.toWord).flatten <:+: v.1) ∨
      ∃ a : FreeGroup (Fin m), ∃ K : ℕ, a ^ n ∈ relators n r ∧
        v.1 <:+: (List.replicate K a.toWord).flatten ∧
        max ((v.1.length : ℚ) / a.toWord.length + 32) 64 ≤ v.2)
    (hRotation : List.IsRotated (pieces.map Prod.fst).flatten A.toWord) :
    (∑ p ∈ s, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤ (pieces.map Prod.snd).sum + 15 := by
  classical
  have hWhole : ∀ v ∈ pieces, ∀ P R : List (Fin m × Bool), A.toWord = P ++ v.1 ++ R →
      (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + v.1.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) ≤ v.2 := by
    intro v hv P R hword
    rcases hPiece v hv with ⟨U, V, hUV, hvv, hU, hV⟩ | ordinary
    · rw [hUV, hvv]
      exact rank_adjacent_free_mass hm hn hbound hr hprev A s hdata P U V R (hUV ▸ hword) hU hV
    rcases ordinary with ⟨hbudget, hfree⟩ | ⟨a, K, ha, hperiod, hbudget⟩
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
        max p.1.1.length (y ++ middle).length : ℕ) : ℚ) / p.2.toWord.length) ≤ v.2 + 15 := by
    intro v hv x y middle hword hA
    have hx : x <:+: v.1 := ⟨[], y, by simpa only [List.nil_append] using hword.symm⟩
    have hy : y <:+: v.1 := ⟨x, [], by simpa only [List.append_nil] using hword.symm⟩
    rcases hPiece v hv with ⟨U, V, hUV, hvv, hU, hV⟩ | ordinary
    · rw [hvv]
      rcases List.append_eq_append_iff.mp (hUV.symm.trans hword) with ⟨J, hx', hV'⟩ | ⟨J, hU', hy'⟩
      · have hyl : y <:+: V := ⟨J, [], by simpa only [List.append_nil] using hV'.symm⟩
        have hj : J <:+: V := ⟨[], y, by simpa only [List.nil_append] using hV'.symm⟩
        have left := rank_edge_free_interval_intersection_mass_lt_fifteen m n hm hn hbound r hr
            hprev A
          [] y (middle ++ x) (by simpa only [List.nil_append, List.append_assoc] using hA)
          (fun b hb hh => hV b hb (hh.trans hyl)) s hdata (Or.inl rfl)
        have right := rank_adjacent_free_mass hm hn hbound hr hprev A s hdata (y ++ middle) U J []
          (by simpa only [hx', List.append_nil, List.append_assoc] using hA) hU
          (fun b hb hh => hV b hb (hh.trans hj))
        have both := add_le_add left.le right
        rw [add_comm (46 : ℚ) 15]
        simpa only [Burnside495.intersection, List.length_nil, Nat.zero_add, Nat.max_zero,
            hx'] using both
      · have hj : J <:+: U := ⟨x, [], by simpa only [List.append_nil] using hU'.symm⟩
        have hxr : x <:+: U := ⟨[], J, by simpa only [List.nil_append] using hU'.symm⟩
        have left := rank_adjacent_free_mass hm hn hbound hr hprev A s hdata [] J V (middle ++ x)
          (by simpa only [hy', List.nil_append, List.append_assoc] using hA)
          (fun b hb hh => hU b hb (hh.trans hj)) hV
        have right := rank_edge_free_interval_intersection_mass_lt_fifteen m n hm hn hbound r hr
            hprev A
          (y ++ middle) x [] (by simpa only [List.append_nil] using hA)
          (fun b hb hh => hU b hb (hh.trans hxr)) s hdata (Or.inr rfl)
        simpa only [Burnside495.intersection, List.length_nil, Nat.zero_add, Nat.max_zero, hy']
          using add_le_add left right.le
    refine le_trans ?_ (le_add_of_nonneg_right (show (0 : ℚ) ≤ 15 from Nat.cast_nonneg 15) : v.2 ≤
        v.2 + 15)
    rw [← add_zero v.2]
    rcases ordinary with ⟨hbudget, hfree⟩ | ⟨a, K, ha, hperiod, hbudget⟩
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
  exact occurrence_sum_le_cyclic_piece_budgets A s
    (fun p hp => ((isMaximalRankOccurrence_iff n r A _ _ _).mp (hdata p hp).1).2.1)
    pieces hPiecesNe 15 hWhole hSplit hRotation

end BurnsideX.Proof
