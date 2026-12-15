/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationState
public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedFragments
public import LeanPool.BurnsideX.Proof.Turns.FreeFragments
public import LeanPool.BurnsideX.ART.Turns.ComplementLength
public import LeanPool.BurnsideX.Proof.Word.PreparationFrontierCuts

/-! # Actual input budgets keep a short turn suffix inside its old frontier -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Derive the two separate seam budgets from the actual bounded input and
the state's nonterminal free middle before comparing the supplied suffix.
Neither a current-rank canonical word nor a completed preparation is assumed. -/
theorem rank_preparation_short_right_frontier_strict (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hκ : κ ≤ (n : ℚ) / 2 + 89)
    (A B p₀ q₀ X C P Q S U V : FreeGroup (Fin m))
    (hsmallA : ¬HasLargeRankPower n s κ A)
    (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C P Q S U V)
    (L u R x y output : List (Fin m × Bool)) (a : FreeGroup (Fin m)) (K : ℕ)
    (hmark : IsMaximalRankOccurrence n s C L u R) (ha : a ^ n ∈ relators n s)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hmeasure : (κ + 46) * a.toWord.length < (u.length : ℚ))
    (hP : P.toWord = L ++ x) (hS : S.toWord = y ++ R)
    (hsplit : u = x ++ Q.toWord ++ y)
    (hshort : ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length)
    (houtput : output <:+ u ++ R)
    (houtputShort : output.length < R.length + 30 * a.toWord.length) :
    output <:+ S.toWord ∧ output.length < S.toWord.length := by
  have hroot := root_properties_of_pow_mem_relators n s (by omega) hs a ha
  have hlarge : HasLargeRankPower n s (κ + 46) C :=
    (hasLargeRankPower_iff n s (κ + 46) C).mpr
      ⟨a, hroot.1, hroot.2, ha, K, u, hu.isInfix,
        ⟨L, R, ((isMaximalRankOccurrence_iff n s C L u R).mp hmark).2.1.symm⟩,
        hmeasure⟩
  have hxA : x <:+: A.toWord := ⟨L, U.toWord ++ X.toWord, by
    simp only [hstate.left, hP, List.append_assoc]⟩
  have hxu : x <:+: u := by
    rw [hsplit]
    exact ⟨[], Q.toWord ++ y, by simp only [List.nil_append, List.append_assoc]⟩
  have hQu : Q.toWord <:+: u := ⟨x, y, hsplit.symm⟩
  have hxbound := rank_fractional_infix_length_le_of_bounded n s (by omega) hs κ A a
    hsmallA ha K x hxA (hxu.trans hu.isInfix)
  have hQbound := rank_fractional_infix_length_lt_of_rank_power_free
    m n hm hn hbound s hs hprev a ha 46 K Q.toWord Q.toWord
      (hstate.nonterminal_middle hlarge) (List.infix_refl _) (hQu.trans hu.isInfix)
  have hQboundQ : (Q.toWord.length : ℚ) < 46 * a.toWord.length := by exact_mod_cast hQbound
  have hlength : ((n : ℚ) - 30) * a.toWord.length < (u.length : ℚ) := by
    by_cases hnegative : u.length ≤ n * a.toWord.length
    · have hsum := (complement_prefix_and_length a hroot.2 n u K hu hnegative
        ((a ^ n)⁻¹ * FreeGroup.mk u) rfl).2
      have hsumQ : (u.length : ℚ) + ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length =
          (n : ℚ) * a.toWord.length := by exact_mod_cast hsum
      have hshortQ : (((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length : ℚ) <
          30 * a.toWord.length := by exact_mod_cast hshort
      rw [sub_mul]
      linarith only [hsumQ, hshortQ]
    · have hpositive : (n : ℚ) * a.toWord.length < (u.length : ℚ) := by
        exact_mod_cast (show n * a.toWord.length < u.length by omega)
      have hnonneg : (0 : ℚ) ≤ 30 * a.toWord.length :=
        mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      rw [sub_mul]
      linarith only [hpositive, hnonneg]
  have hcut := preparation_short_output_suffix_strict n a.toWord.length κ
    u x Q.toWord y R output (by omega) hκ hsplit hlength hxbound hQboundQ houtput houtputShort
  simpa only [hS] using hcut

end BurnsideX.Proof
