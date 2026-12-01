/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryEndpointInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryPreparationReverse

/-! # The inverse of an actual auxiliary prepared/refined endpoint -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The reverse preparation uses C inverse and the reverse of the actual
refinement chain. No new endpoint or auxiliary group operation is chosen. -/
theorem RankAuxiliaryPreparedEndpointHypotheses.reverse (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {A B D : FreeGroup (Fin m)}
    (h : RankAuxiliaryPreparedEndpointHypotheses m n s A B D) :
    RankAuxiliaryPreparedEndpointHypotheses m n s B⁻¹ A⁻¹ D⁻¹ := by
  have hsmall (q : ℚ) (H : FreeGroup (Fin m))
      (hH : ¬HasLargeRankPower n s q H) : ¬HasLargeRankPower n s q H⁻¹ := by
    intro hlarge
    exact hH (by simpa only [inv_inv] using hlarge.inv_of_core n s (by omega) (by omega) hprev)
  obtain ⟨p, q, X, C, L, Q, R, U, V, hprepared, hpath⟩ := h.history
  exact {
    left := canonicalWords_inv (hprev (s - 1) le_rfl) B h.right
    right := canonicalWords_inv (hprev (s - 1) le_rfl) A h.left
    left_bounded := hsmall _ B h.right_bounded
    right_bounded := hsmall _ A h.left_bounded
    canonical := canonicalWords_inv (hprev (s - 1) le_rfl) D h.canonical
    bounded := hsmall _ D h.bounded
    history := ⟨q⁻¹, p⁻¹, X, C⁻¹, R⁻¹, Q⁻¹, L⁻¹, V⁻¹, U⁻¹,
      rank_auxiliary_prepared_history_reverse m n hm hn hbound s hs hprev
        A B p q X C L Q R U V hprepared,
      rank_measured_turn_chain_inv m n hm hn hbound s (by omega) hprev hpath⟩ }

end BurnsideX.Proof
