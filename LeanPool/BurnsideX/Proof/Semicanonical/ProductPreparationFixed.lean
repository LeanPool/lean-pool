/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationInterface
public import LeanPool.BurnsideX.Proof.Turns.BoundedSource

/-! # Preparation of an already bounded product is the empty seam history -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem RankPreparedProductHypotheses.eq_normalized_product_of_bound
    {m n s : ℕ} (hn : 0 < n) {κ μ : ℚ} (hgap : μ < κ + 46)
    {A B p₀ q₀ X C L Q R U V : FreeGroup (Fin m)}
    (h : RankPreparedProductHypotheses m n s κ A B p₀ q₀ X C L Q R U V)
    (hsmall : ¬HasLargeRankPower n s μ (rankCanonicalForm n (s - 1) (A * B))) :
    C = rankCanonicalForm n (s - 1) (A * B) := by
  have hno (Y : FreeGroup (Fin m)) :
      ¬IsRankTurnAtLeast n s (κ + 46) (rankCanonicalForm n (s - 1) (A * B)) Y :=
    not_isRankTurnAtLeast_of_source_bound n s hn μ (κ + 46) hgap _ Y hsmall
  exact (Relation.reflTransGen_iff_eq hno).mp h.trace

end BurnsideX.Proof
