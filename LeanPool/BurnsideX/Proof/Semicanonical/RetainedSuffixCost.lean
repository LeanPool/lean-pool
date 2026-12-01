/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.OneSidedMiddleCost
public import LeanPool.BurnsideX.Proof.Semicanonical.FreeMiddleCost
public import LeanPool.BurnsideX.Proof.Turns.RightEndpointProtection
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle

/-! # A short retained suffix after two power-free correction fragments -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two 15-free fragments followed by fewer than thirty retained periods
give cost descent. Short suffixes give a 46-free middle. Long ones protect
the old right endpoint, giving a one-sided 60-free middle and surcharge 276. -/
theorem rankOccurrenceCost_decreases_of_short_retained_suffix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L u R P X Y t : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hP : P <+: L) (hwordB : B.toWord = P ++ X ++ Y ++ t ++ R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (ht : t <:+ u) (hshort : t.length < 30 * a.toWord.length)
    (hcounted : (78 : ℚ) * a.toWord.length ≤ u.length)
    (hlarge : (n : ℚ) / 2 + 9 * 15 < (u.length : ℚ) / a.toWord.length)
    (hX : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: X)
    (hY : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: Y) :
    rankOccurrenceCost n r B + 1 ≤ rankOccurrenceCost n r A := by
  obtain ⟨D, hD⟩ := hP
  let Q := X ++ Y ++ t
  have hAword := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  have hframeA : A.toWord = P ++ D ++ u ++ [] ++ R := by
    simpa only [List.append_nil, hD] using hAword
  have hframeB : B.toWord = P ++ Q ++ R := by simpa only [Q, List.append_assoc] using hwordB
  have hframeMax : IsMaximalRankOccurrence n r A (P ++ D) u ([] ++ R) := by
    simpa only [hD, List.nil_append] using hmax
  have htin : t <:+: (List.replicate K a.toWord).flatten := ht.isInfix.trans hu.isInfix
  have noPower (j : ℕ) (hj : 16 ≤ j) (hsmall : t.length < j * a.toWord.length)
      (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) :
      ¬(List.replicate (30 + j) b.toWord).flatten <:+: Q := by
    have hleft := not_replicate_infix_append b.toWord X Y 15 15 (hX b hb) (hY b hb)
    have hright := not_rank_power_in_short_fractional m n hm hn hbound r hr hprev
      a ha t K j hj htin hsmall b hb
    exact not_replicate_infix_append b.toWord (X ++ Y) t 30 j hleft hright
  by_cases hlong : 16 * a.toWord.length ≤ t.length
  · apply rankOccurrenceCost_one_sided_middle_decreases m n hm hn hbound r hr hprev A B
      P D u [] R Q hframeA hframeB hframeMax a ha K hu hcounted hlarge 60 (by omega) (by omega)
      (noPower 30 (by omega) hshort)
    intro M v S hnew
    by_cases hafter : P.length ≤ M.length
    · exact Or.inl hafter
    · right
      by_contra hcross
      obtain ⟨_, hocc, ⟨b, J, hb, hv⟩, _⟩ := (isMaximalRankOccurrence_iff n r B M v S).mp hnew
      exact not_cross_both_cuts_of_long_old_suffix m n hm hn hbound r hr hprev A B
        L u R P (X ++ Y) t M v S hmax (by simpa only [List.append_assoc] using hwordB)
          hocc a b ha hb K J hu hv ht hlong (by omega)
          (by dsimp only [Q] at hcross; simp only [List.length_append] at hcross ⊢; omega)
  · exact rankOccurrenceCost_free_middle_decreases m n hm hn hbound r hr hprev A B
      P D u [] R Q hframeA hframeB hframeMax a ha K hu hcounted hlarge
        (noPower 16 (by omega) (by omega))

end BurnsideX.Proof
