/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle

/-! # The actual overlap beyond a free correction cut -/

@[expose] public section

namespace BurnsideX.Proof

open ART

section

variable {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)

include hm hn hbound hr hprev in
theorem exists_overlap_of_large_shrink_at_free_cut
    (A D a : FreeGroup (Fin m)) (P S L u R M v T : List (Fin m × Bool))
    (hword : A.toWord = P ++ D.toWord ++ S)
    (hfree : IsPowerFreeModulo n (r - 1) 15 D)
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hvMax : IsMaximalRankOccurrence n r A M v T)
    (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hstart : L.length < M.length) (hcentral : M.length ≤ P.length + D.toWord.length)
    (low : ℕ) (hAnchor : max L.length P.length ≤ L.length + low)
    (hShrink : low + 30 * a.toWord.length < u.length) :
    ∃ o : List (Fin m × Bool), o <:+ u ∧ o <+: v ∧ 15 * a.toWord.length < o.length ∧
      u.length < low + (15 * a.toWord.length + o.length) ∧
      L.length + u.length = M.length + o.length := by
  have hnpos := (Nat.succ_pos 490).trans_le hbound
  have hwordU := ((isMaximalRankOccurrence_iff n r A L u R).mp huMax).2.1
  have hwordV := ((isMaximalRankOccurrence_iff n r A M v T).mp hvMax).2.1
  have hcut := rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev
    a ha K 15 (Nat.succ_pos 14) A.toWord L u R P D.toWord S hwordU hword hu
    (not_rank_power_fifteen_in_free_fragment n r hnpos hr D hfree D.toWord (List.infix_refl _))
  have hCharge : 15 * a.toWord.length + 15 * a.toWord.length = 30 * a.toWord.length :=
    (Nat.add_mul 15 15 a.toWord.length).symm
  have hHalf : 15 * a.toWord.length ≤ 30 * a.toWord.length :=
    (Nat.le_add_right _ _).trans_eq hCharge
  have hLow : low < u.length := (Nat.le_add_right _ _).trans_lt hShrink
  have hAnchorU := hAnchor.trans (Nat.add_le_add_left hLow.le L.length)
  have hEndPast : P.length + D.toWord.length < L.length + u.length := by
    apply lt_of_not_ge
    intro hEndIn
    have hcut' := hcut
    rw [min_eq_left hEndIn] at hcut'
    have hshort : L.length + u.length < max L.length P.length + 15 * a.toWord.length :=
      (Nat.add_sub_of_le hAnchorU).symm.trans_lt (Nat.add_lt_add_left hcut' _)
    have hSmall : u.length < low + 15 * a.toWord.length := by
      apply Nat.lt_of_add_lt_add_left (n := L.length)
      exact hshort.trans_le ((Nat.add_le_add_right hAnchor _).trans_eq (Nat.add_assoc _ _ _))
    exact (not_lt_of_ge (hShrink.le.trans' (Nat.add_le_add_left hHalf low))) hSmall
  rw [min_eq_right hEndPast.le] at hcut
  have hAnchorCut : max L.length P.length ≤ P.length + D.toWord.length :=
    max_le (hstart.le.trans hcentral) (Nat.le_add_right _ _)
  have hFreeEnd : P.length + D.toWord.length < max L.length P.length + 15 * a.toWord.length :=
    (Nat.add_sub_of_le hAnchorCut).symm.trans_lt (Nat.add_lt_add_left hcut _)
  have hend := huMax.end_lt_of_start_lt A L u R M v T hvMax hstart
  obtain ⟨B, o, C, hM, hu', hv', _⟩ := exists_pieces_of_crossing_literal_intervals
    A.toWord L u R M v T hwordU hwordV hstart.le hend.le (hcentral.trans hEndPast.le)
  have hPosition : L.length + u.length = M.length + o.length := by
    rw [hM, hu', List.length_append, List.length_append, Nat.add_assoc]
  have hTotal : u.length < low + (15 * a.toWord.length + o.length) := by
    apply Nat.lt_of_add_lt_add_left (n := L.length)
    calc
      L.length + u.length = M.length + o.length := hPosition
      _ ≤ P.length + D.toWord.length + o.length := Nat.add_le_add_right hcentral _
      _ < max L.length P.length + 15 * a.toWord.length + o.length :=
        Nat.add_lt_add_right hFreeEnd _
      _ = max L.length P.length + (15 * a.toWord.length + o.length) := Nat.add_assoc _ _ _
      _ ≤ (L.length + low) + (15 * a.toWord.length + o.length) := Nat.add_le_add_right hAnchor _
      _ = _ := Nat.add_assoc _ _ _
  have hLong : 15 * a.toWord.length < o.length := by
    apply lt_of_not_ge
    intro ho
    have hLe := (Nat.add_le_add_left ho (15 * a.toWord.length)).trans_eq hCharge
    exact (not_lt_of_ge hShrink.le) (hTotal.trans_le (Nat.add_le_add_left hLe low))
  exact ⟨o, ⟨B, hu'.symm⟩, ⟨C, hv'.symm⟩, hLong, hTotal, hPosition⟩

end

end BurnsideX.Proof
