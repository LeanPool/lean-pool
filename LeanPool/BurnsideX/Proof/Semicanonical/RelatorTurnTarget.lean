/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core

/-! # The old quotient identifies a correctly phased complementary half-turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Geometry supplies the conjugated relator at the actual marked cut.
Old quotient classification then identifies the turn target with the inverse
normalized complementary half; the current relator is not killed in this
calculation. -/
theorem normalized_turn_eq_inverse_complement_of_old_phase {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles)
    (R U V a : FreeGroup (Fin m)) (L u T : List (Fin m × Bool))
    (hword : R.toWord = U.toWord ++ V.toWord)
    (hmark : (rankCanonicalForm n i U).toWord = L ++ u ++ T)
    (hphase : QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j))
        (FreeGroup.mk L * a ^ n * (FreeGroup.mk L)⁻¹) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) R) :
    rankCanonicalForm n i
        (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk T) =
      (rankCanonicalForm n i V)⁻¹ := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators (m := m) n j))
  have hR : R = U * V := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hword
  have hS : rankCanonicalForm n i U = FreeGroup.mk L * FreeGroup.mk u * FreeGroup.mk T := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hmark
  have hcoset : f (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk T) = f V⁻¹ := by
    calc
      _ = (f (FreeGroup.mk L * a ^ n * (FreeGroup.mk L)⁻¹))⁻¹ *
          f (rankCanonicalForm n i U) := by
        rw [hS]
        simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      _ = (f R)⁻¹ * f U := by rw [hphase, rankCanonicalForm_preserves_coset hcore U]
      _ = f V⁻¹ := by
        rw [hR]
        simp only [map_mul, map_inv, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hnorm := (hcore.classify _ _).mpr hcoset
  simpa only [hcore.inv V] using hnorm

end BurnsideX.Proof
