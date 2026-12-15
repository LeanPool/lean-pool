/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BandLaws
public import LeanPool.BurnsideX.Proof.Turns.InverseWords

/-! # Literal inversion respects the bounded-turn quotient before group laws -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem IsSemicanonicalTurnEquivalent.inv (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {A B : FreeGroup (Fin m)} (h : IsSemicanonicalTurnEquivalent n s A B) :
    IsSemicanonicalTurnEquivalent n s A⁻¹ B⁻¹ := by
  have hdomain (X : FreeGroup (Fin m))
      (hX : X ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) X) :
      X⁻¹ ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) X⁻¹ := by
    refine ⟨canonicalWords_inv (hprev (s - 1) le_rfl) X hX.1, ?_⟩
    intro hlarge
    have hback := hlarge.inv_of_core n s (by omega) hs hprev
    exact hX.2 (by simpa only [inv_inv] using hback)
  obtain ⟨hA, hB, hpath⟩ := (isSemicanonicalTurnEquivalent_iff n s A B).mp h
  refine (isSemicanonicalTurnEquivalent_iff n s A⁻¹ B⁻¹).mpr
    ⟨hdomain A hA, hdomain B hB, ?_⟩
  clear h hA hB
  induction hpath with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact ih.tail ⟨hdomain _ hstep.1, hdomain _ hstep.2.1,
      hstep.2.2.inv m n hm hn hbound s hs hprev⟩

end BurnsideX.Proof
