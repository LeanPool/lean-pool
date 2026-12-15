/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InverseWords

/-! # Invert an actual measured-turn chain without changing its threshold -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rank_measured_turn_chain_inv (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {μ : ℚ} {A B : FreeGroup (Fin m)}
    (hpath : Relation.ReflTransGen (IsRankTurnAtLeast n r μ) A B) :
    Relation.ReflTransGen (IsRankTurnAtLeast n r μ) A⁻¹ B⁻¹ := by
  induction hpath with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.inv m n hm hn hbound r hr hprev)

end BurnsideX.Proof
