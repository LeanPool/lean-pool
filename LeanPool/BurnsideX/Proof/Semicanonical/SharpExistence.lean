/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.Greedy
public import LeanPool.BurnsideX.Proof.Semicanonical.Refinement

/-! # Existence at the paper's final semicanonical threshold -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every preceding-rank canonical word has a λ-semicanonical form for
λ=n/2+46, in the same rank-r quotient class, obtained by actual rank turns.
This combines the ordinary greedy bound and the finite sharper scan. -/
theorem exists_lambda_semicanonical_rankTurn_chain (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1)) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (r - 1) ∧
      ¬HasLargeRankPower n r ((n : ℚ) / 2 + 3 * 15 + 1) B ∧
      Relation.ReflTransGen (IsRankTurn n r) A B ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) B =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) A := by
  obtain ⟨C, hC, hsmallC, hAC, _⟩ := exists_semicanonical_rankTurn_chain m n hm hn hbound r hr hprev
    ((n : ℚ) / 2 + 135) (by norm_num) A hA
  obtain ⟨hband, hκmax, _⟩ := refinement_threshold_bounds n hbound
  obtain ⟨B, hB, hsmallB, hCB⟩ := exists_semicanonical_refinement_chain m n hm hn hbound r hr hprev
    ((n : ℚ) / 2 + 15) ((n : ℚ) / 2 + 135) le_rfl hband hκmax C hC hsmallC
  have hCBraw : Relation.ReflTransGen (IsRankTurn n r) C B :=
    Relation.ReflTransGen.mono
      (r := fun X Y => ¬HasLargeRankPower n r ((n : ℚ) / 2 + 135 + 31) X ∧
        ¬HasLargeRankPower n r ((n : ℚ) / 2 + 135 + 31) Y ∧
          IsRankTurnAtLeast n r ((n : ℚ) / 2 + 15) X Y)
      (p := IsRankTurn n r) (fun _ _ hstep => hstep.2.2.isRankTurn) _ _ hCB
  have hchain := hAC.trans hCBraw
  have hthreshold : (n : ℚ) / 2 + 15 + 31 = (n : ℚ) / 2 + 3 * 15 + 1 := by ring
  rw [hthreshold] at hsmallB
  exact ⟨B, hB, hsmallB, hchain, rankTurn_chain_preserves_coset (hprev (r - 1) le_rfl) hchain⟩

end BurnsideX.Proof
