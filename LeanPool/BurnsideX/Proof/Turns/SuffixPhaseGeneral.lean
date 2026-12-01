/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PeriodCuts

/-! # A long common suffix fixes the endpoint phase for every rank-root power -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A common long suffix identifies the period at its actual starting cut,
and hence identifies every conjugated power at the shared right endpoint.
The containing exponents may be arbitrary; neither occurrence has an upper
length bound or needs to be contained in the relator's n-th power. -/
theorem conjugated_rank_powers_eq_of_common_long_suffix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (u v x : List (Fin m × Bool)) (K J : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hxu : x <:+ u) (hxv : x <:+ v) (hlong : 16 * a.toWord.length ≤ x.length) :
    ∀ N : ℕ, (FreeGroup.mk u)⁻¹ * a ^ N * FreeGroup.mk u =
      (FreeGroup.mk v)⁻¹ * b ^ N * FreeGroup.mk v := by
  obtain ⟨P, hP⟩ := hxu
  obtain ⟨Q, hQ⟩ := hxv
  obtain ⟨c, hc, hclen, hxc, hconjP⟩ := exists_rank_period_at_cut
    m n hm hn hbound r hr hprev a ha P x K (by rw [hP]; exact hu)
  obtain ⟨d, hd, _, hxd, hconjQ⟩ := exists_rank_period_at_cut
    m n hm hn hbound r hr hprev b hb Q x J (by rw [hQ]; exact hv)
  have hcd : c = d := eq_of_aligned_rank_periods_long n r (by omega) hr c d hc hd x K J
    hxc hxd (by simpa only [hclen] using hlong)
  intro N
  calc
    _ = (FreeGroup.mk x)⁻¹ * ((FreeGroup.mk P)⁻¹ * a ^ N * FreeGroup.mk P) * FreeGroup.mk x := by
      rw [← hP]
      simp only [← FreeGroup.mul_mk, mul_inv_rev, mul_assoc]
    _ = (FreeGroup.mk x)⁻¹ * c ^ N * FreeGroup.mk x := by rw [hconjP N]
    _ = (FreeGroup.mk x)⁻¹ * d ^ N * FreeGroup.mk x := by rw [hcd]
    _ = (FreeGroup.mk v)⁻¹ * b ^ N * FreeGroup.mk v := by
      rw [← hconjQ N, ← hQ]
      simp only [← FreeGroup.mul_mk, mul_inv_rev, mul_assoc]

end BurnsideX.Proof
