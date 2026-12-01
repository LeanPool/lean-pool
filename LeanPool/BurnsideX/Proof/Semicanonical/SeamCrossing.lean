/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.SeamTraces

/-! # An oversized occurrence crosses both actual cuts of a rank-free middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem bounded_rank_free_middle_occurrence_crosses (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (q : ℕ) (W P S a : FreeGroup (Fin m)) (Q : List (Fin m × Bool))
    (hword : W.toWord = P.toWord ++ Q ++ S.toWord)
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate q b.toWord).flatten <:+: Q)
    (L u R : List (Fin m × Bool)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hocc : W.toWord = L ++ u ++ R)
    (hlarge : (κ + q) * a.toWord.length < (u.length : ℚ)) :
    ∃ x z : List (Fin m × Bool), P.toWord = L ++ x ∧ S.toWord = z ++ R ∧
      u = x ++ Q ++ z ∧ x ≠ [] ∧ z ≠ [] := by
  have hstrict : κ * a.toWord.length < (u.length : ℚ) := by
    have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg q
    have hle : κ * (a.toWord.length : ℚ) ≤ (κ + q) * a.toWord.length :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact hle.trans_lt hlarge
  have hleft : P.toWord.length ≤ L.length + u.length := by
    by_contra hnot
    have hsub := isInfix_of_literal_interval_containment W.toWord L u R [] P.toWord
      (Q ++ S.toWord) hocc (by simpa only [List.nil_append, List.append_assoc] using hword)
      (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega)
    have hsmall := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ P a
      hP ha K u hsub hu.isInfix
    exact hstrict.not_ge hsmall
  have hright : L.length ≤ P.toWord.length + Q.length := by
    by_contra hnot
    have hlen := congrArg List.length hocc
    have hlen' := congrArg List.length hword
    simp only [List.length_append] at hlen hlen'
    have hsub := isInfix_of_literal_interval_containment W.toWord L u R
      (P.toWord ++ Q) S.toWord [] hocc (by simpa only [List.append_nil] using hword)
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    have hsmall := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ S a
      hS ha K u hsub hu.isInfix
    exact hstrict.not_ge hsmall
  obtain ⟨x, y, z, hpieces, hxP, hyQ, hzS, hxpos, hypos⟩ :=
    exists_positioned_three_intersection W.toWord L u R P.toWord Q S.toWord
      hocc hword hleft hright
  have hxU : x <:+: u := by rw [hpieces]; exact List.infix_append_left.trans List.infix_append_left
  have hyU : y <:+: u := ⟨x, z, hpieces.symm⟩
  have hzU : z <:+: u := by rw [hpieces]; exact List.infix_append_right
  have hxbound := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ P a
    hP ha K x hxP (hxU.trans hu.isInfix)
  have hzbound := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ S a
    hS ha K z hzS (hzU.trans hu.isInfix)
  have hyshort := rank_fractional_infix_length_lt_of_rank_power_free m n hm hn hbound r hr hprev
    a ha q K Q y hQ hyQ (hyU.trans hu.isInfix)
  have hyshortQ : (y.length : ℚ) < (q : ℚ) * a.toWord.length := by exact_mod_cast hyshort
  have hsum : (u.length : ℚ) = (x.length : ℚ) + y.length + z.length := by
    rw [hpieces, List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
  simp only [add_mul] at hlarge
  have hxpositive : 0 < x.length := by
    have h : (0 : ℚ) < x.length := by linarith only [hlarge, hsum, hzbound, hyshortQ]
    exact_mod_cast h
  have hzpositive : 0 < z.length := by
    have h : (0 : ℚ) < z.length := by linarith only [hlarge, hsum, hxbound, hyshortQ]
    exact_mod_cast h
  have hlength := congrArg List.length hpieces
  simp only [List.length_append] at hlength
  have hstart : L.length < P.toWord.length := by omega
  have hend : P.toWord.length + Q.length < L.length + u.length := by omega
  obtain ⟨x', z', hP', hS', hu'⟩ := exists_pieces_of_literal_interval_containment
    W.toWord P.toWord Q S.toWord L u R hword hocc hstart.le hend.le
  refine ⟨x', z', hP', hS', hu', ?_, ?_⟩
  · intro hnil
    have h := congrArg List.length hP'
    simp only [hnil, List.length_append, List.length_nil, Nat.add_zero] at h
    omega
  · intro hnil
    have h := congrArg List.length hu'
    have hP'' := congrArg List.length hP'
    simp only [hnil, List.length_append, List.length_nil, Nat.add_zero] at h hP''
    omega

end BurnsideX.Proof
