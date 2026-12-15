/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Measured
public import LeanPool.BurnsideX.Proof.Turns.Reversible

/-! # Turns between bounded semicanonical words must themselves be long -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If both endpoints are κ-semicanonical and κ≤n−46, the designated turned
occurrence has measure strictly greater than n−κ−30 and at most κ.
The lower bound follows from the actual inverse complement, whose period
length equals that of the original occurrence. -/
theorem rank_occurrence_bounds_of_semicanonical_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hκ : κ ≤ ((n - 46 : ℕ) : ℚ))
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hsmallA : ¬HasLargeRankPower n r κ A) (hsmallB : ¬HasLargeRankPower n r κ B)
    (L u R : List (Fin m × Bool)) (a : FreeGroup (Fin m)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R) (ha : a ^ n ∈ relators n r)
    (hu : u <+: (List.replicate K a.toWord).flatten) (hlo : 15 * a.toWord.length ≤ u.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)) :
    ((n : ℚ) - κ - 30) * (a.toWord.length : ℚ) < (u.length : ℚ) ∧
      (u.length : ℚ) ≤ κ * (a.toWord.length : ℚ) := by
  have hupper := hmax.length_le_of_not_hasLargeRankPower n r (by omega) hr κ A L u R a ha K hu
      hsmallA
  have hhiQ := hupper.trans (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg a.toWord.length))
  have hhi : u.length ≤ (n - 46) * a.toWord.length := by exact_mod_cast hhiQ
  obtain ⟨C, L₀, w, R₀, b, J, hC, _, _, hmaxC, hb, hw, hblen, _, hlower, _⟩ :=
    exists_reversible_rank_turn_of_bounded_occurrence m n hm hn hbound r hr hprev
      A hA L u R hmax a ha K hu hlo hhi
  have hCB : C = B := hC.trans hB.symm
  rw [hCB] at hmaxC
  have hwBound := hmaxC.length_le_of_not_hasLargeRankPower n r (by omega) hr κ B L₀ w R₀ b hb J hw
      hsmallB
  rw [hblen] at hwBound
  have hsum : ((n : ℚ) - 30) * (a.toWord.length : ℚ) < (u.length : ℚ) + w.length := by
    have h : (((n - 30 : ℕ) : ℚ) * (a.toWord.length : ℚ)) < (u.length : ℚ) + w.length := by
      exact_mod_cast hlower
    simpa only [Nat.cast_sub (show 30 ≤ n by omega), Nat.cast_ofNat] using h
  have htotal := hsum.trans_le (add_le_add le_rfl hwBound)
  refine ⟨?_, hupper⟩
  calc
    ((n : ℚ) - κ - 30) * (a.toWord.length : ℚ) =
        ((n : ℚ) - 30) * a.toWord.length - κ * a.toWord.length := by ring
    _ < u.length := (sub_lt_iff_lt_add).mpr htotal

/-- Retain the same designated turn witness while deriving its stronger
measure bound from boundedness of both endpoint words. -/
theorem IsRankTurnAtLeast.raise_threshold_between_bounded_words (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hκ : κ ≤ ((n - 46 : ℕ) : ℚ))
    (A B : FreeGroup (Fin m)) (hturn : IsRankTurnAtLeast n r 15 A B)
    (hsmallA : ¬HasLargeRankPower n r κ A) (hsmallB : ¬HasLargeRankPower n r κ B) :
    IsRankTurnAtLeast n r ((n : ℚ) - κ - 30) A B := by
  obtain ⟨hA, L, u, R, a, K, hmax, ha, hu, hmeasure, hB⟩ := (isRankTurnAtLeast_iff n r 15 A B).mp
      hturn
  have hlo : 15 * a.toWord.length ≤ u.length := by exact_mod_cast hmeasure
  have hboundU := rank_occurrence_bounds_of_semicanonical_turn m n hm hn hbound r hr hprev
    κ hκ A B hA hsmallA hsmallB L u R a K hmax ha hu hlo hB
  exact (isRankTurnAtLeast_iff n r ((n : ℚ) - κ - 30) A B).mpr
    ⟨hA, L, u, R, a, K, hmax, ha, hu, hboundU.1.le, hB⟩

/-- For the n−123 semicanonical domain used to choose winners, every allowed
turn has measure at least ninety-three. The strict lower bound is retained
in `rank_occurrence_bounds_of_semicanonical_turn`. -/
theorem IsRankTurnAtLeast.ninetythree_of_winner_domain_bounds (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (hturn : IsRankTurnAtLeast n r 15 A B)
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) - 123) A)
    (hsmallB : ¬HasLargeRankPower n r ((n : ℚ) - 123) B) :
    IsRankTurnAtLeast n r 93 A B := by
  have hκ : (n : ℚ) - 123 ≤ ((n - 46 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (show 46 ≤ n by omega), Nat.cast_ofNat]
    exact sub_le_sub_left (by norm_num : (46 : ℚ) ≤ 123) n
  have hstrong := IsRankTurnAtLeast.raise_threshold_between_bounded_words m n hm hn hbound r hr
      hprev
    ((n : ℚ) - 123) hκ A B hturn hsmallA hsmallB
  convert hstrong using 1; ring

end BurnsideX.Proof
