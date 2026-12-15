/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InvertedComplement

/-! # A long common suffix fixes the relator at the right endpoint -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A long surviving suffix fixes the conjugated relator at the occurrence's
right endpoint, even when its aligned root at the left endpoint rotates.
This is the phase information needed to commute overlapping turns. -/
theorem conjugated_relator_eq_of_common_long_suffix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (u v x : List (Fin m × Bool))
    (hu : u <+: (List.replicate n a.toWord).flatten)
    (hv : v <+: (List.replicate n b.toWord).flatten)
    (hxu : x <:+ u) (hxv : x <:+ v) (hlong : 16 * a.toWord.length ≤ x.length) :
    (FreeGroup.mk u)⁻¹ * a ^ n * FreeGroup.mk u =
      (FreeGroup.mk v)⁻¹ * b ^ n * FreeGroup.mk v := by
  obtain ⟨c, hc, hclen, huc, hcompU⟩ := exists_inverse_complement_period m n hm hn hbound r hr hprev
    a ((a ^ n)⁻¹ * FreeGroup.mk u) ha u hu rfl
  obtain ⟨d, hd, _, hvd, hcompV⟩ := exists_inverse_complement_period m n hm hn hbound r hr hprev
    b ((b ^ n)⁻¹ * FreeGroup.mk v) hb v hv rfl
  have hcd : c = d := eq_of_aligned_rank_periods_long n r (by omega) hr c d hc hd
    (FreeGroup.invRev x) n n ((invRev_isSuffix hxu).trans huc) ((invRev_isSuffix hxv).trans hvd)
    (by simpa only [hclen, FreeGroup.invRev_length] using hlong)
  have huEnd : (FreeGroup.mk u)⁻¹ * a ^ n * FreeGroup.mk u = (c ^ n)⁻¹ := by
    simpa only [mul_inv_rev, inv_inv, ← FreeGroup.inv_mk, mul_assoc, inv_mul_cancel, mul_one]
      using congrArg (fun t : FreeGroup (Fin m) => t * FreeGroup.mk u) hcompU
  have hvEnd : (FreeGroup.mk v)⁻¹ * b ^ n * FreeGroup.mk v = (d ^ n)⁻¹ := by
    simpa only [mul_inv_rev, inv_inv, ← FreeGroup.inv_mk, mul_assoc, inv_mul_cancel, mul_one]
      using congrArg (fun t : FreeGroup (Fin m) => t * FreeGroup.mk v) hcompV
  exact huEnd.trans ((congrArg (fun t : FreeGroup (Fin m) => (t ^ n)⁻¹) hcd).trans hvEnd.symm)

end BurnsideX.Proof
