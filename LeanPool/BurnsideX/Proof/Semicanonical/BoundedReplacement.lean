/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedFragments
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntersection
public import Mathlib.Tactic.Linarith

/-! # A nonspanning short middle adds only its own measure -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An occurrence whose middle intersection is shorter than q periods and
which does not span that middle uses at most one bounded outside trace. -/
theorem fractional_occurrence_lt_of_nonspanning_middle {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) (κ : ℚ) (q : ℕ) (hq : 0 < q)
    (B P S a : FreeGroup (Fin m)) (Q L u R : List (Fin m × Bool))
    (hword : B.toWord = P.toWord ++ Q ++ S.toWord)
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten) (hocc : B.toWord = L ++ u ++ R)
    (hshort : min (L.length + u.length) (P.toWord.length + Q.length) -
      max L.length P.toWord.length < q * a.toWord.length)
    (hnospan : ¬(L.length ≤ P.toWord.length ∧ P.toWord.length + Q.length ≤ L.length + u.length)) :
    (u.length : ℚ) < (κ + q) * a.toWord.length := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r hn hr a ha).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp
        h))
  have hqd : (0 : ℚ) < (q : ℚ) * a.toWord.length :=
    mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hapos)
  have outside (D : FreeGroup (Fin m)) (hD : ¬HasLargeRankPower n r κ D)
      (hsub : u <:+: D.toWord) : (u.length : ℚ) < (κ + q) * a.toWord.length := by
    have hsmall := rank_fractional_infix_length_le_of_bounded n r hn hr κ D a hD ha K u hsub
        hu.isInfix
    rw [add_mul]
    linarith only [hsmall, hqd]
  by_cases hleft : P.toWord.length ≤ L.length + u.length
  · by_cases hright : L.length ≤ P.toWord.length + Q.length
    · obtain ⟨x, y, z, hpieces, hxP, _, hzS, hxpos, hypos⟩ :=
        exists_positioned_three_intersection B.toWord L u R P.toWord Q S.toWord hocc hword hleft
            hright
      have hxU : x <:+: u := by
        rw [hpieces]
        exact List.infix_append_left.trans List.infix_append_left
      have hzU : z <:+: u := by rw [hpieces]; exact List.infix_append_right
      have hxbound := rank_fractional_infix_length_le_of_bounded n r hn hr κ P a hP ha K x hxP
          (hxU.trans hu.isInfix)
      have hzbound := rank_fractional_infix_length_le_of_bounded n r hn hr κ S a hS ha K z hzS
          (hzU.trans hu.isInfix)
      have hlen := congrArg List.length hpieces
      simp only [List.length_append] at hlen
      have hyshort : y.length < q * a.toWord.length := by omega
      have hyshortQ : (y.length : ℚ) < (q : ℚ) * a.toWord.length := by exact_mod_cast hyshort
      have hsum : (u.length : ℚ) = (x.length : ℚ) + y.length + z.length := by exact_mod_cast hlen
      rw [add_mul]
      by_cases hbefore : L.length ≤ P.toWord.length
      · have hz : z.length = 0 := by omega
        have hzQ : (z.length : ℚ) = 0 := by exact_mod_cast hz
        linarith only [hsum, hxbound, hyshortQ, hzQ]
      · have hx : x.length = 0 := by omega
        have hxQ : (x.length : ℚ) = 0 := by exact_mod_cast hx
        linarith only [hsum, hzbound, hyshortQ, hxQ]
    · apply outside S hS
      have hlen := congrArg List.length hocc
      have hlen' := congrArg List.length hword
      simp only [List.length_append] at hlen hlen'
      exact isInfix_of_literal_interval_containment B.toWord L u R (P.toWord ++ Q) S.toWord []
        hocc (by simpa only [List.append_nil] using hword)
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
  · apply outside P hP
    exact isInfix_of_literal_interval_containment B.toWord L u R [] P.toWord (Q ++ S.toWord)
      hocc (by simpa only [List.nil_append, List.append_assoc] using hword)
      (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega)

/-- Before the end of the changed middle, only the bounded left context
can contribute an outside trace. No bound on the right context is needed. -/
theorem fractional_occurrence_lt_of_short_middle_before_end {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) (κ : ℚ) (q : ℕ) (hq : 0 < q)
    (B P S a : FreeGroup (Fin m)) (Q L u R : List (Fin m × Bool))
    (hword : B.toWord = P.toWord ++ Q ++ S.toWord)
    (hP : ¬HasLargeRankPower n r κ P) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten) (hocc : B.toWord = L ++ u ++ R)
    (hshort : min (L.length + u.length) (P.toWord.length + Q.length) -
      max L.length P.toWord.length < q * a.toWord.length)
    (hend : L.length + u.length ≤ P.toWord.length + Q.length) :
    (u.length : ℚ) < (κ + q) * a.toWord.length := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r hn hr a ha).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp
        h))
  have hqd : (0 : ℚ) < (q : ℚ) * a.toWord.length :=
    mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hapos)
  by_cases hleft : P.toWord.length ≤ L.length + u.length
  · obtain ⟨x, y, z, hpieces, hxP, _, _, hxpos, hypos⟩ :=
      exists_positioned_three_intersection B.toWord L u R P.toWord Q S.toWord hocc hword hleft
          (by omega)
    have hxU : x <:+: u := by
      rw [hpieces]
      exact List.infix_append_left.trans List.infix_append_left
    have hxbound := rank_fractional_infix_length_le_of_bounded n r hn hr κ P a hP ha K x hxP
        (hxU.trans hu.isInfix)
    have hlen := congrArg List.length hpieces
    simp only [List.length_append] at hlen
    have hz : z.length = 0 := by omega
    have hyshort : y.length < q * a.toWord.length := by omega
    have hyshortQ : (y.length : ℚ) < (q : ℚ) * a.toWord.length := by exact_mod_cast hyshort
    have hsum : (u.length : ℚ) = (x.length : ℚ) + y.length := by exact_mod_cast (show u.length =
        x.length + y.length by omega)
    rw [add_mul]
    linarith only [hsum, hxbound, hyshortQ]
  · have hsub := isInfix_of_literal_interval_containment B.toWord L u R [] P.toWord (Q ++ S.toWord)
      hocc (by simpa only [List.nil_append, List.append_assoc] using hword)
      (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega)
    have hsmall := rank_fractional_infix_length_le_of_bounded n r hn hr κ P a hP ha K u hsub
        hu.isInfix
    rw [add_mul]
    linarith only [hsmall, hqd]

end BurnsideX.Proof
