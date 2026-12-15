/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core

/-! # The old normal form of a turn with the original relator phase -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual prefix cut's conjugated relator identifies the true-side
output in the OLD quotient. The current quotient, in which the relator
already vanishes, would not supply this calculation. -/
theorem rankCanonicalForm_phased_prefix_complement {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n r triangles)
    (A U V R b : FreeGroup (Fin m)) (hA : A = rankCanonicalForm n r U)
    (hR : R.toWord = U.toWord ++ V.toWord)
    (L u T : List (Fin m × Bool)) (hword : A.toWord = L ++ u ++ T)
    (hphase : QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ r, relators n j))
        (FreeGroup.mk L * b ^ n * (FreeGroup.mk L)⁻¹) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ r, relators n j)) R) :
    rankCanonicalForm n r
      (FreeGroup.mk L * (b ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk T) =
        (rankCanonicalForm n r V)⁻¹ := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ r, relators (m := m) n j))
  have hAgroup : A = FreeGroup.mk L * FreeGroup.mk u * FreeGroup.mk T := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hword
  have hRgroup : R = U * V := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hR
  have hAq : f A = f U := by rw [hA]; exact rankCanonicalForm_preserves_coset hcore U
  have hquot :
      f (FreeGroup.mk L * (b ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk T) = f V⁻¹ := by
    calc
      _ = (f (FreeGroup.mk L * b ^ n * (FreeGroup.mk L)⁻¹))⁻¹ * f A := by
        rw [hAgroup]
        simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      _ = (f R)⁻¹ * f U := by rw [hphase, hAq]
      _ = f (R⁻¹ * U) := by rw [map_mul, map_inv]
      _ = _ := by rw [hRgroup, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact ((hcore.classify _ _).mpr hquot).trans (hcore.inv V)

end BurnsideX.Proof
