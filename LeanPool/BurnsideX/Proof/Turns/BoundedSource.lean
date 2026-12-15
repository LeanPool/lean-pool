/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Measured

/-! # A measured turn cannot start above the source's fractional-power bound -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem not_isRankTurnAtLeast_of_source_bound {m : ℕ}
    (n s : ℕ) (hn : 0 < n) (μ ν : ℚ) (hgap : μ < ν)
    (A B : FreeGroup (Fin m)) (hsmall : ¬HasLargeRankPower n s μ A) :
    ¬IsRankTurnAtLeast n s ν A B := by
  intro hturn
  obtain ⟨_, L, u, R, a, K, hmax, ha, hu, hmeasure, _⟩ :=
    (isRankTurnAtLeast_iff n s ν A B).mp hturn
  have hmax' := (isMaximalRankOccurrence_iff n s A L u R).mp hmax
  obtain ⟨haprim, hacyc⟩ := root_properties_of_pow_mem_relators n s hn hmax'.1 a ha
  have hapos : (0 : ℚ) < a.toWord.length := by
    exact_mod_cast List.length_pos_iff.mpr
      (fun h => haprim.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  exact hsmall ((hasLargeRankPower_iff n s μ A).mpr
    ⟨a, haprim, hacyc, ha, K, u, hu.isInfix, ⟨L, R, hmax'.2.1.symm⟩,
      (mul_lt_mul_of_pos_right hgap hapos).trans_le hmeasure⟩)

end BurnsideX.Proof
