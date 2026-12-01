/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RelatorTurnTarget
public import LeanPool.BurnsideX.Proof.Semicanonical.RelatorHalfMarkedPhase

/-! # The designated complement turn between the two current relator halves -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: the retained periodic part of the same raw balanced relator half
has a maximal prolongation of measure at least fifteen. Its designated turn,
using old correcting triangles and old quotient classification only, has the
exact inverse-normalized complementary half as target. Endpoint bounds and
the bounded-chain packaging are separate deductions. -/
theorem rank_current_relator_normalized_halves_measured_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (R U V : FreeGroup (Fin m)) (hR : R ∈ relators n s) (hne : R ≠ 1)
    (hword : R.toWord = U.toWord ++ V.toWord)
    (hUhalf : 2 * U.toWord.length ≤ R.toWord.length + 1)
    (hVhalf : 2 * V.toWord.length ≤ R.toWord.length + 1) :
    IsRankTurnAtLeast n s 15 (rankCanonicalForm n (s - 1) U)
      (rankCanonicalForm n (s - 1) V)⁻¹ := by
  obtain ⟨L, u, T, a, K, hmax, ha, hu, hmeasure, hphase⟩ :=
    exists_current_relator_half_marked_old_phase m n hm hn hbound s hs
      triangles hprev R U V hR hne hword hUhalf hVhalf
  have hcore := (hprev (s - 1) le_rfl).toRankCoreHypotheses
  apply (isRankTurnAtLeast_iff n s 15 _ _).mpr
  refine ⟨rankCanonicalForm_mem hcore U, L, u, T, a, K, hmax, ha, hu, hmeasure, ?_⟩
  exact (normalized_turn_eq_inverse_complement_of_old_phase hcore R U V a L u T
    hword ((isMaximalRankOccurrence_iff n s _ L u T).mp hmax).2.1 hphase).symm

end BurnsideX.Proof
