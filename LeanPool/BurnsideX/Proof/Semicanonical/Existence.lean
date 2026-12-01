/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Quotients
public import LeanPool.BurnsideX.ART.Semicanonical.Termination

/-!
# Semicanonical forms from quantitative turn progress

The actual cost and its progress estimate must still be supplied by the
higher-rank turn analysis. This theorem adds no cost or progress axiom.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Once the greedy cost and its uniform turn decrease are established, the
generic descent theorem produces a finite semicanonical turn sequence in the
same rank-r quotient class. Only preceding-rank canonical laws are used. -/
theorem exists_semicanonical_chain_of_decreasing_turns {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n (r - 1) triangles) (q : ℚ)
    (cost : FreeGroup (Fin m) → ℚ)
    (hnonneg : ∀ A ∈ canonicalWords n (r - 1), 0 ≤ cost A)
    (hprogress : ∀ A ∈ canonicalWords n (r - 1), HasLargeRankPower n r q A →
      ∃ B, IsRankTurn n r A B ∧ cost B + 1 ≤ cost A)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1)) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (r - 1) ∧
      ¬HasLargeRankPower n r q B ∧ Relation.ReflTransGen (IsRankTurn n r) A B ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) B =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) A := by
  classical
  have hstep : ∀ X : FreeGroup (Fin m), X ∈ canonicalWords n (r - 1) →
      ¬(¬HasLargeRankPower n r q X) → ∃ Y, Y ∈ canonicalWords n (r - 1) ∧
        IsRankTurn n r X Y ∧ cost Y + 1 ≤ cost X := by
    intro X hX hnot
    obtain ⟨Y, hturn, hcost⟩ := hprogress X hX (not_not.mp hnot)
    exact ⟨Y, hturn.mem_canonicalWords hprev, hturn, hcost⟩
  obtain ⟨B, hB, hterminal, hseq⟩ := exists_terminal_of_rat_descent (IsRankTurn n r)
    (fun B => B ∈ canonicalWords n (r - 1)) (fun B => ¬HasLargeRankPower n r q B)
    cost hnonneg hstep A hA
  exact ⟨B, hB, hterminal, hseq, rankTurn_chain_preserves_coset hprev hseq⟩

end BurnsideX.Proof
