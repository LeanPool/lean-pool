/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CorrectingCapBounds

/-! # The integer margin of a free cap absorbs one final letter -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A literal fifteen-free cap followed by at most one letter adds at most
fifteen periods, since a fragment in the cap has integer length strictly
less than fifteen full periods. No freeness of the joined cap is asserted. -/
theorem not_hasLargeRankPower_of_cap_and_last_letter (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hκ : 0 ≤ κ) (P E F B : FreeGroup (Fin m))
    (hword : B.toWord = P.toWord ++ E.toWord ++ F.toWord)
    (hP : ¬HasLargeRankPower n s κ P)
    (hE : IsPowerFreeModulo n (s - 1) 15 E)
    (hF : F.toWord.length ≤ 1) : ¬HasLargeRankPower n s (κ + 15) B := by
  intro hlarge
  obtain ⟨a, ha, _, hrel, K, u, hperiod, hu, hlong⟩ :=
    (hasLargeRankPower_iff n s (κ + 15) B).mp hlarge
  obtain ⟨L, R, hLR⟩ := hu
  have hocc : B.toWord = L ++ u ++ R := hLR.symm
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have haposQ : (1 : ℚ) ≤ a.toWord.length := by exact_mod_cast hapos
  by_cases hbefore : L.length + u.length < P.toWord.length
  · have huP : u <:+: P.toWord := isInfix_of_literal_interval_containment
      B.toWord L u R [] P.toWord (E.toWord ++ F.toWord) hocc
      (by simpa only [List.nil_append, List.append_assoc] using hword)
      (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega)
    have hb := rank_fractional_infix_length_le_of_bounded n s (by omega) hs κ P a
      hP hrel K u huP hperiod
    rw [add_mul] at hlong
    nlinarith only [hlong, hb, haposQ]
  by_cases hafter : P.toWord.length + E.toWord.length < L.length
  · have huF : u <:+: F.toWord := isInfix_of_literal_interval_containment
      B.toWord L u R (P.toWord ++ E.toWord) F.toWord [] hocc
      (by simpa only [List.append_nil] using hword)
      (by simp only [List.length_append]; omega) (by
        have hlen := congrArg List.length hocc
        have hlen' := congrArg List.length hword
        simp only [List.length_append] at hlen hlen'
        simp only [List.length_append]
        omega)
    have huLen : u.length ≤ 1 := huF.length_le.trans hF
    have huQ : (u.length : ℚ) ≤ 1 := by exact_mod_cast huLen
    have hnonneg := mul_nonneg hκ (Nat.cast_nonneg a.toWord.length : (0 : ℚ) ≤ _)
    rw [add_mul] at hlong
    linarith only [hlong, huQ, hnonneg, haposQ]
  obtain ⟨x, y, z, hpieces, hx, hy, hz, _, _⟩ :=
    exists_positioned_three_intersection B.toWord L u R P.toWord E.toWord F.toWord
      hocc hword (by omega) (by omega)
  have hxU : x <:+: u := by
    rw [hpieces]
    exact List.infix_append_left.trans List.infix_append_left
  have hyU : y <:+: u := by
    rw [hpieces]
    exact List.infix_append_right.trans List.infix_append_left
  have hxb := rank_fractional_infix_length_le_of_bounded n s (by omega) hs κ P a
    hP hrel K x hx (hxU.trans hperiod)
  have hyb := rank_fractional_infix_length_lt_of_powerFreeModulo m n hm hn hbound s hs
    hprev a E hrel 15 K hE y hy (hyU.trans hperiod)
  have hzb : z.length ≤ 1 := hz.length_le.trans hF
  have hyz : y.length + z.length ≤ 15 * a.toWord.length := by omega
  have hyzQ : (y.length : ℚ) + z.length ≤ 15 * (a.toWord.length : ℚ) := by
    exact_mod_cast hyz
  have hlen := congrArg List.length hpieces
  simp only [List.length_append] at hlen
  have hlenQ : (u.length : ℚ) = (x.length : ℚ) + y.length + z.length := by
    exact_mod_cast hlen
  rw [add_mul] at hlong
  linarith only [hlong, hxb, hyzQ, hlenQ]

end BurnsideX.Proof
