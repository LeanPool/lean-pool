/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Interface
public import Mathlib.Logic.Relation

/-! # Quotient classes of finite turn sequences -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every finite forward turn chain preserves its rank-r quotient class. -/
theorem rankTurn_chain_preserves_coset {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n (r - 1) triangles)
    {A B : FreeGroup (Fin m)} (hseq : Relation.ReflTransGen (IsRankTurn n r) A B) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) B =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) A := by
  induction hseq with
  | refl => rfl
  | tail _ hstep ih => exact (hstep.preserves_coset hprev).trans ih

end BurnsideX.Proof
