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
public import Mathlib.Tactic.Linarith

/-! # The actual total length of an oversized preparation seam -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The two input bounds and the state's actual 46-free middle bound this
SAME crossing occurrence by 2*kappa+46 periods. -/
theorem rank_preparation_crossing_length_lt_two_bounds (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (A B p₀ q₀ X C P Q S U V : FreeGroup (Fin m))
    (hsmallA : ¬HasLargeRankPower n s κ A) (hsmallB : ¬HasLargeRankPower n s κ B)
    (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C P Q S U V)
    (L u R x y : List (Fin m × Bool)) (a : FreeGroup (Fin m)) (K : ℕ)
    (hmark : IsMaximalRankOccurrence n s C L u R) (ha : a ^ n ∈ relators n s)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hmeasure : (κ + 46) * a.toWord.length < (u.length : ℚ))
    (hP : P.toWord = L ++ x) (hS : S.toWord = y ++ R)
    (hsplit : u = x ++ Q.toWord ++ y) :
    (u.length : ℚ) < (2 * κ + 46) * a.toWord.length := by
  have hroot := root_properties_of_pow_mem_relators n s (by omega) hs a ha
  have hlarge : HasLargeRankPower n s (κ + 46) C :=
    (hasLargeRankPower_iff n s (κ + 46) C).mpr
      ⟨a, hroot.1, hroot.2, ha, K, u, hu.isInfix,
        ⟨L, R, ((isMaximalRankOccurrence_iff n s C L u R).mp hmark).2.1.symm⟩,
        hmeasure⟩
  have hxA : x <:+: A.toWord := ⟨L, U.toWord ++ X.toWord, by
    simp only [hstate.left, hP, List.append_assoc]⟩
  have hyB : y <:+: B.toWord := ⟨X⁻¹.toWord ++ V.toWord, R, by
    simp only [hstate.right, hS, List.append_assoc]⟩
  have hxu : x <:+: u := by
    rw [hsplit]
    exact ⟨[], Q.toWord ++ y, by simp only [List.nil_append, List.append_assoc]⟩
  have hyu : y <:+: u := by rw [hsplit]; exact List.infix_append_right
  have hQu : Q.toWord <:+: u := ⟨x, y, hsplit.symm⟩
  have hxbound := rank_fractional_infix_length_le_of_bounded n s (by omega) hs κ A a
    hsmallA ha K x hxA (hxu.trans hu.isInfix)
  have hybound := rank_fractional_infix_length_le_of_bounded n s (by omega) hs κ B a
    hsmallB ha K y hyB (hyu.trans hu.isInfix)
  have hQshort := rank_fractional_infix_length_lt_of_rank_power_free
    m n hm hn hbound s hs hprev a ha 46 K Q.toWord Q.toWord
      (hstate.nonterminal_middle hlarge) (List.infix_refl _) (hQu.trans hu.isInfix)
  have hQbound : (Q.toWord.length : ℚ) < 46 * a.toWord.length := by exact_mod_cast hQshort
  have hsum : (u.length : ℚ) = (x.length : ℚ) + Q.toWord.length + y.length := by
    rw [hsplit, List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
  nlinarith only [hxbound, hybound, hQbound, hsum]

end BurnsideX.Proof
