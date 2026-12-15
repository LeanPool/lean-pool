/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneSides

/-!
# The exceptional rank-two protected boundaries

The supplied side shape is proved by the rank-one selected-family construction.
It is not asserted for every triangle satisfying the standalone predicate.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A constructed rank-one side, prefixed by one literal letter, has the
rank-two freeness needed by a protected fold. -/
theorem isPowerFreeModulo_two_cons_of_rankOne_side {m : ℕ} (n : ℕ)
    (E D : FreeGroup (Fin m)) (x : Fin m × Bool)
    (hshape : E = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ,
      a.toWord.length = 1 ∧ E = a ^ k)
    (hword : D.toWord = x :: E.toWord) : IsPowerFreeModulo n 2 15 D := by
  rcases hshape with hE | ⟨a, k, ha, hE⟩
  · apply isPowerFreeModulo_of_single_letter_prefix n 2 (by omega) D x x 0
    simp only [hword, hE, FreeGroup.toWord_one, List.replicate_zero, List.append_nil]
  · obtain ⟨c, K, hmono⟩ := exists_monochromatic_word_of_zpow_single_letter
      a E ha (k : ℤ) (by simpa only [zpow_natCast] using hE)
    apply isPowerFreeModulo_of_single_letter_prefix n 2 (by omega) D x c K
    simp only [hword, hmono, List.singleton_append]

/-- The corresponding rank-two estimate at the right protected boundary. -/
theorem isPowerFreeModulo_two_append_singleton_of_rankOne_side {m : ℕ} (n : ℕ)
    (E D : FreeGroup (Fin m)) (x : Fin m × Bool)
    (hshape : E = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ,
      a.toWord.length = 1 ∧ E = a ^ k)
    (hword : D.toWord = E.toWord ++ [x]) : IsPowerFreeModulo n 2 15 D := by
  rcases hshape with hE | ⟨a, k, ha, hE⟩
  · apply isPowerFreeModulo_of_single_letter_suffix n 2 (by omega) D x x 0
    simp only [hword, hE, FreeGroup.toWord_one, List.replicate_zero]
  · obtain ⟨c, K, hmono⟩ := exists_monochromatic_word_of_zpow_single_letter
      a E ha (k : ℤ) (by simpa only [zpow_natCast] using hE)
    apply isPowerFreeModulo_of_single_letter_suffix n 2 (by omega) D x c K
    rw [hword, hmono]

end BurnsideX.Proof
