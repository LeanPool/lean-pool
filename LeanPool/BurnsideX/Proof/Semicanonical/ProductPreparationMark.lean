/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationState
public import LeanPool.BurnsideX.Proof.Semicanonical.SeamCrossing
public import LeanPool.BurnsideX.Proof.Turns.LargeOccurrence

/-! # The actual oversized occurrence in an unfinished preparation state -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_rank_product_preparation_crossing_mark (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hthreshold : 16 ≤ κ + 46)
    (A B p₀ q₀ X C P Q S U V : FreeGroup (Fin m))
    (hsmallA : ¬HasLargeRankPower n s κ A) (hsmallB : ¬HasLargeRankPower n s κ B)
    (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C P Q S U V)
    (hlarge : HasLargeRankPower n s (κ + 46) C) :
    ∃ L u R x y : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
      IsMaximalRankOccurrence n s C L u R ∧ a ^ n ∈ relators n s ∧
      u <+: (List.replicate K a.toWord).flatten ∧
      (κ + 46) * a.toWord.length < (u.length : ℚ) ∧
      P.toWord = L ++ x ∧ S.toWord = y ++ R ∧ u = x ++ Q.toWord ++ y ∧
      x ≠ [] ∧ y ≠ [] := by
  have hpA : P.toWord <+: A.toWord :=
    ⟨U.toWord ++ X.toWord, by simpa only [List.append_assoc] using hstate.left.symm⟩
  have hsB : S.toWord <:+ B.toWord :=
    ⟨X⁻¹.toWord ++ V.toWord, hstate.right.symm⟩
  have hpSmall := not_hasLargeRankPower_of_infix hsmallA hpA.isInfix
  have hsSmall := not_hasLargeRankPower_of_infix hsmallB hsB.isInfix
  obtain ⟨L, u, R, a, K, hmax, ha, hu, hmeasure⟩ :=
    hlarge.exists_maximal_occurrence m n hm hn hbound s hs hprev (κ + 46) hthreshold C
  have hocc := ((isMaximalRankOccurrence_iff n s C L u R).mp hmax).2.1
  obtain ⟨x, y, hp, hs', hsplit, hx, hy⟩ := bounded_rank_free_middle_occurrence_crosses
    m n hm hn hbound s hs hprev κ 46 C P S a Q.toWord hstate.word hpSmall hsSmall
      (hstate.nonterminal_middle hlarge) L u R ha K hu hocc hmeasure
  exact ⟨L, u, R, x, y, a, K, hmax, ha, hu, hmeasure, hp, hs', hsplit, hx, hy⟩

end BurnsideX.Proof
