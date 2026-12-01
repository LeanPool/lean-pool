/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.NormalizedFactorCaps

/-! # Actual old normalization pieces of a current-relator fraction

A fitting correction retains the original two caps and source factor. A
covering correction instead supplies four separately free actual output
pieces. The stronger universal two-cap statement is not asserted here.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_current_relator_fraction_caps_or_four_free_pieces
    {m : ℕ} (n s : ℕ) (hn : 0 < n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (R U : FreeGroup (Fin m)) (hR : R ∈ relators n s)
    (hU : U.toWord <:+: R.toWord) :
    (∃ D P E : FreeGroup (Fin m),
      (rankCanonicalForm n (s - 1) U).toWord = D.toWord ++ P.toWord ++ E.toWord ∧
      P.toWord <:+: U.toWord ∧ IsPowerFreeModulo n (s - 1) 15 D ∧
        IsPowerFreeModulo n (s - 1) 15 E) ∨
    ∃ D₀ D₁ D₂ D₃ : FreeGroup (Fin m),
      (rankCanonicalForm n (s - 1) U).toWord =
        D₀.toWord ++ D₁.toWord ++ D₂.toWord ++ D₃.toWord ∧
      IsPowerFreeModulo n (s - 1) 15 D₀ ∧ IsPowerFreeModulo n (s - 1) 15 D₁ ∧
      IsPowerFreeModulo n (s - 1) 15 D₂ ∧ IsPowerFreeModulo n (s - 1) 15 D₃ := by
  have hCyclic : IsCyclicallyCanonical n (s - 1) R := by
    by_cases hs2 : s = 2
    · subst s
      obtain ⟨a, _, _, _, hCan, _⟩ := (mem_relators_two_iff n R).mp hR
      exact hCan
    · obtain ⟨a, _, _, hCan, _⟩ :=
        (mem_relators_ge_three_iff n s hn (by omega) R).mp hR
      exact hCan
  obtain ⟨_, ⟨A, hA, hPower⟩, _⟩ :=
    (isCyclicallyCanonical_pos_iff n (s - 1) (by omega) R).mp hCyclic
  have hRprefix : R.toWord <+: (List.replicate 15 R.toWord).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix R.toWord (show 1 ≤ 15 by omega)
  exact exists_normalized_factor_caps_or_four_free_pieces n (s - 1) hprev A U hA
    (hU.trans (hRprefix.isInfix.trans hPower))

end BurnsideX.Proof
